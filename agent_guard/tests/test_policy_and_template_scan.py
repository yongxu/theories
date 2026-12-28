"""Tests for unified agent_guard.policy, (path, op, tracked) handling, template scan, and opt-in telemetry."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from agent_guard import executors as ag_exec  # noqa: E402
from agent_guard import policy as ag_policy  # noqa: E402
from agent_guard import tx as ag_tx  # noqa: E402
from agent_guard.policy import (  # noqa: E402
    classify_sensitive_touch,
    has_secret_like_content,
    is_env_template_path,
    is_sensitive_path,
)
from agent_guard.tx import (  # noqa: E402
    MAX_TEMPLATE_SCAN_BYTES,
    SandboxPolicy,
    TxError,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_diff,
    tx_exec,
)


def _read_audit(state_dir: Path) -> list[dict]:
    audit = state_dir / "audit.jsonl"
    if not audit.is_file():
        return []
    return [json.loads(line) for line in audit.read_text(encoding="utf-8").splitlines() if line.strip()]


def _init_git_repo(repo: Path) -> None:
    subprocess.run(["git", "-C", os.fspath(repo), "init", "-q"], check=True)
    subprocess.run(["git", "-C", os.fspath(repo), "config", "user.email", "t@example.com"], check=True)
    subprocess.run(["git", "-C", os.fspath(repo), "config", "user.name", "Test"], check=True)


class TestPolicyParityAndClassification(unittest.TestCase):
    def test_shared_constants_and_gnupg_parity(self) -> None:
        self.assertIn(".gnupg", ag_policy._SENSITIVE_DIRS)
        self.assertIs(ag_tx._SENSITIVE_DIRS, ag_policy._SENSITIVE_DIRS)
        self.assertIs(ag_exec._SENSITIVE_DIRS, ag_policy._SENSITIVE_DIRS)
        self.assertIs(ag_tx._SENSITIVE_BASENAMES, ag_policy._SENSITIVE_BASENAMES)
        self.assertIs(ag_exec._SENSITIVE_BASENAMES, ag_policy._SENSITIVE_BASENAMES)
        self.assertIs(ag_tx._SENSITIVE_GIT_ENTRIES, ag_policy._SENSITIVE_GIT_ENTRIES)
        self.assertIs(ag_exec._SENSITIVE_GIT_ENTRIES, ag_policy._SENSITIVE_GIT_ENTRIES)
        self.assertIs(ag_tx._NON_SENSITIVE_ENV_TEMPLATES, ag_policy._NON_SENSITIVE_ENV_TEMPLATES)
        self.assertIs(ag_exec._NON_SENSITIVE_ENV_TEMPLATES, ag_policy._NON_SENSITIVE_ENV_TEMPLATES)
        self.assertIs(ag_tx._is_sensitive_path, ag_policy.is_sensitive_path)
        self.assertIs(ag_exec._is_sensitive_path, ag_policy.is_sensitive_path)

        for path in (
            ".gnupg",
            ".gnupg/secring.gpg",
            ".GNUPG/private-keys-v1.d/key",
            "home/.gnupg/pubring.kbx",
            "a/.ssh/../b",
            ".ssh/.env.example",
            ".git/hooks/.env.template",
        ):
            with self.subTest(path=path):
                self.assertTrue(is_sensitive_path(path))
                self.assertTrue(ag_tx._is_sensitive_path(path))
                self.assertTrue(ag_exec._is_sensitive_path(path))

        self.assertTrue(is_env_template_path(".env.example"))
        self.assertTrue(is_env_template_path("sub/.ENV.SAMPLE"))
        self.assertTrue(is_env_template_path(".env.template"))
        self.assertFalse(is_env_template_path(".env"))
        self.assertFalse(is_env_template_path(".env.local"))

    def test_classify_sensitive_touch_matrix(self) -> None:
        # Non-sensitive
        d_ns = classify_sensitive_touch("src/app.py", "modify", tracked=True)
        self.assertEqual((d_ns.action, d_ns.reason, d_ns.notice), ("allow", "NON_SENSITIVE", None))

        # Tracked sensitive delete allowed with history notice
        d_td = classify_sensitive_touch(".env", "delete", tracked=True)
        self.assertEqual(d_td.action, "allow")
        self.assertEqual(d_td.reason, "TRACKED_SENSITIVE_DELETE_ALLOWED")
        self.assertIsNotNone(d_td.notice)
        self.assertIn("git history", d_td.notice or "")

        # Untracked sensitive delete requires confirmation
        d_ud = classify_sensitive_touch(".env", "delete", tracked=False)
        self.assertEqual(d_ud.action, "confirm")
        self.assertEqual(d_ud.reason, "UNTRACKED_SENSITIVE_DELETE_CONFIRM")
        self.assertIsNotNone(d_ud.notice)
        self.assertIn("allow_sensitive=True", d_ud.notice or "")

        # All mutating ops on sensitive paths remain blocked even if tracked
        for op in ("add", "modify", "chmod", "symlink"):
            for tracked in (True, False):
                with self.subTest(op=op, tracked=tracked):
                    dec = classify_sensitive_touch(".env", op, tracked=tracked)
                    self.assertEqual(dec.action, "block")
                    self.assertEqual(dec.reason, "SENSITIVE_PATH_BLOCKED")

        # Sensitive dir wins over template basename
        d_ssh_tpl = classify_sensitive_touch(".ssh/.env.example", "add", tracked=False, content=b"FOO=bar\n")
        self.assertEqual(d_ssh_tpl.action, "block")
        self.assertEqual(d_ssh_tpl.reason, "SENSITIVE_PATH_BLOCKED")

        # Template delete allowed
        d_tpl_del = classify_sensitive_touch(".env.example", "delete", tracked=True)
        self.assertEqual((d_tpl_del.action, d_tpl_del.reason), ("allow", "ENV_TEMPLATE_DELETE"))


class TestTemplateSecretScan(unittest.TestCase):
    def test_clean_template_allowed(self) -> None:
        clean_env = "\n".join(
            [
                "# Application configuration template",
                "EMPTY_KEY=",
                'QUOTED_EMPTY=""',
                "DB_PASS=changeme",
                "OTHER_PASS=change_me",
                "THIRD_TOKEN=replace_me",
                "OPENAI_API_KEY=your_openai_api_key_here",
                "OPENAI_PLACEHOLDER_1=sk-your-openai-key-here",
                "OPENAI_PLACEHOLDER_2=sk-placeholder-value",
                "OPENAI_PLACEHOLDER_3=sk-example-key-123456",
                "OPENAI_PLACEHOLDER_4=sk-xxxxxxxxxxxx",
                "ALT_KEY=your-key-here",
                "SAMPLE_SECRET=example_secret_value_12345",
                "DUMMY_TOKEN=dummy_token_value_12345",
                "TEST_SECRET=test_secret_value_12345",
                "SAMPLE_TOKEN=sample_token_123456",
                "TODO_KEY=todo_fill_me_in_later",
                "PLACEHOLDER_TOKEN=placeholder_value_123456",
                "MASKED_SECRET=xxxxxxxxxxxx12345678",
                "ZERO_SECRET=00000000000000000000",
                "ANGLE_SECRET=<YOUR_API_KEY_HERE>",
                "INTERP_SECRET=${MY_RUNTIME_SECRET}",
                "HOST=localhost",
                "LOOPBACK=127.0.0.1",
                "LOCAL_URL=http://localhost:3000/api",
                "DEBUG=true",
                "ENABLE_CACHE=false",
                "PORT=8080",
                "API_KEY=short",
                "MAX_TOKENS=4096",
                "MAX_TOKENS=1000000",
                "MAX_OUTPUT_TOKENS=16384",
                "AWS_REGION=us-east-1",
                "AWS_DEFAULT_REGION=ap-southeast-1",
                "# (API_KEY=your_api_key_here)",
                "# API_KEY=${VAULT_API_KEY_PROD}",
                "# (API_KEY=${VAULT_API_KEY_PROD})",
                "# (MAX_TOKENS=4096)",
                "# e.g. AWS_REGION=us-east-1",
                "DBPASS=changeme",
                "CREDS=placeholder_value_1234",
                "TASK_RUNNER=enabled",
                "DATABASE_URL=postgres://user:pass@localhost:5432/app",
                "STAGING_DB_URL=postgres://user:pass@127.0.0.1:5432/app",
                "DOC_DB_URL=postgres://user:pass@db.example.com:5432/app",
                "EXPORTED_FLAG=yes # inline comment",
                "",
            ]
        ).encode("utf-8")
        hit, detail = has_secret_like_content(clean_env)
        self.assertFalse(hit, msg=f"unexpected secret hit: {detail}")

        dec = classify_sensitive_touch(".env.example", "add", tracked=False, content=clean_env)
        self.assertEqual((dec.action, dec.reason), ("allow", "ENV_TEMPLATE_CLEAN"))

    def test_secret_stuffed_templates_blocked(self) -> None:
        cases = [
            ("openai_sk_proj", "OPENAI_API_KEY=" + "sk-" + "proj-1234567890abcdef1234567890\n"),
            ("stripe_sk_live", "STRIPE_KEY=sk_live_51H1234567890abcdef\n"),
            ("stripe_sk_test", "STRIPE_TEST=" + "sk_" + "test_" + "51H1234567890abcdef\n"),
            ("stripe_rk_live", "STRIPE_RK=" + "rk_" + "live_" + "51H1234567890abcdef\n"),
            ("stripe_pk_live", "STRIPE_PUB=" + "pk_" + "live_" + "51H1234567890abcdef\n"),
            ("sendgrid_sg_bare", "MAIL_CFG=" + "SG." + "abcdefgh1234" + "." + "ijklmnop567890abcd\n"),
            ("sendgrid_sg_comment", "# " + "SG." + "abcdefgh1234" + "." + "ijklmnop567890abcd\n"),
            ("github_ghp", "GITHUB_TOKEN=ghp_1234567890abcdefghijklmnop\n"),
            ("github_gho", "GH_OAUTH=gho_1234567890abcdefghijklmnop\n"),
            ("github_ghs", "GH_APP=ghs_1234567890abcdefghijklmnop\n"),
            ("github_pat", "GH_PAT=github_pat_11ABCDEFG_1234567890\n"),
            ("aws_akia", "AWS_ACCESS_KEY_ID=" + "AKIA" + "IOSFODNN7EXAMPLE\n"),
            ("aws_asia", "AWS_TEMP=ASIAIOSFODNN7EXAMPLE\n"),
            ("gcp_aiza", "GOOGLE_API_KEY=AIzaSyD1234567890abcdef\n"),
            ("slack_xoxb", "SLACK_BOT=xoxb-1234567890-abcdef\n"),
            ("slack_xoxp", "SLACK_USER=xoxp-1234567890-abcdef\n"),
            ("gitlab_glpat", "GITLAB_TOKEN=glpat-1234567890abcdef\n"),
            ("npm_token", "NPM_TOKEN=npm_1234567890abcdef\n"),
            ("hf_token", "HF_TOKEN=hf_1234567890abcdef\n"),
            ("square_sq0", "SQUARE_TOKEN=sq0atp-1234567890abcdef\n"),
            (
                "jwt",
                "JWT=eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NTY3ODkwIn0.dozjgNryP4J3jVmNHl0w5N_XgL0n3I9PlFUP0THsR8U\n",
            ),
            ("private_key_pem", "-----BEGIN RSA " + "PRIVATE KEY-----\nMIIE...\n"),
            ("uri_creds_prod", "DATABASE_URL=postgres://admin:S3cr3tPass@db.prod.internal:5432/app\n"),
            ("high_entropy_classes", "API_SECRET=" + "aB3$eF7!" + "iJ1@mN5#qR\n"),
            ("high_entropy_distinct", "API_SECRET=" + "01234567" + "89abcdef\n"),
            ("max_tokens_non_numeric_secret", "MAX_TOKENS=" + "aB3$eF7!" + "iJ1@mN5#qR9Z\n"),
            ("api_token_real", "API_TOKEN=" + "tok_9f8e7d6c" + "5b4a3210ZYXW\n"),
            ("aws_secret_access_key_real", "AWS_SECRET_ACCESS_KEY=" + "wJalrXUtnFEMI/" + "K7MDENG/bPxRfiCY\n"),
            ("dbpass_indicator", "DB" + "PASS=" + "aB3$eF7!" + "iJ1@mN5#qR\n"),
            ("creds_indicator", "CR" + "EDS=" + "aB3$eF7!" + "iJ1@mN5#qR\n"),
            ("export_quoted_secret", 'export API_SECRET="' + "aB3$eF7!" + 'iJ1@mN5#qR"\n'),
            ("comment_hidden_ghp", "# old token " + "ghp_" + "1234567890abcdefghijklmnop\nPORT=8080\n"),
            ("comment_hidden_sk", "# " + "sk-" + "proj-1234567890abcdef1234567890\n"),
            ("comment_paren_api_key", "# (API_" + "KEY=" + "real_secret_" + "value)\n"),
            ("comment_bracket_dbpass", '# [export DB' + 'PASS="' + "aB3$eF7!" + 'iJ1@mN5#qR"]\n'),
            ("comment_brace_creds", "# {CR" + "EDS='" + "01234567" + "89abcdef'}\n"),
            ("bare_line_private_key", "FOO=bar\n-----BEGIN OPENSSH " + "PRIVATE KEY-----\n"),
        ]
        for label, body in cases:
            with self.subTest(case=label):
                hit, detail = has_secret_like_content(body.encode("utf-8"))
                self.assertTrue(hit, msg=f"expected secret hit for {label}")
                self.assertTrue(bool(detail))
                dec = classify_sensitive_touch(
                    ".env.example",
                    "add",
                    tracked=False,
                    content=body.encode("utf-8"),
                )
                self.assertEqual(dec.action, "block")
                self.assertEqual(dec.reason, "TEMPLATE_SECRET_CONTENT_DETECTED")

    def test_template_scan_linear_time_256k_adversarial(self) -> None:
        import time

        adversarial_inputs = {
            "comment_equals": ("# " + "=" * (256 * 1024 - 2)).encode("utf-8"),
            "comment_huge_kv": ("# (" + "A" * (128 * 1024) + "=" + "B" * (128 * 1024 - 4) + ")").encode("utf-8"),
            "comment_unclosed_quotes": ("# " + 'a="x ' * 45_000).encode("utf-8")[: 256 * 1024],
            "sendgrid_no_second_dot": ("SG." + "a" * (256 * 1024 - 3)).encode("utf-8"),
            "begin_spaces": ("-----BEGIN" + " " * (256 * 1024 - 10)).encode("utf-8"),
            "inline_comment_spaces": ("A=x" + " " * (256 * 1024 - 4) + "y").encode("utf-8"),
        }
        for label, payload in adversarial_inputs.items():
            with self.subTest(case=label):
                t0 = time.monotonic()
                has_secret_like_content(payload)
                elapsed = time.monotonic() - t0
                self.assertLess(elapsed, 0.5, f"{label} took {elapsed:.3f}s (expected <0.5s)")


class TestTxSensitivePolicyAndTelemetry(unittest.TestCase):
    def test_tracked_sensitive_delete_allowed_and_audited(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_tracked_del_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            _init_git_repo(ws)
            (ws / ".env").write_text("OLD_SECRET=abc\n", encoding="utf-8")
            (ws / "keep.txt").write_text("ok\n", encoding="utf-8")
            subprocess.run(["git", "-C", os.fspath(ws), "add", "."], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "commit", "-q", "-m", "init"], check=True)

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", "import os; os.unlink('.env')"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            blast = tx_diff(sess.session_id, state_dir=state_dir)
            self.assertIn(".env", blast.deleted)
            self.assertNotIn(".env", blast.sensitive_paths_touched)
            self.assertNotIn(".env", blast.sensitive_confirm_paths)
            self.assertEqual(blast.sensitive_deletions_allowed, [".env"])
            self.assertTrue(any("git history" in n for n in blast.policy_notices))

            blast_dict = blast.to_dict()
            self.assertEqual(blast_dict["sensitive_deletions_allowed"], [".env"])
            self.assertEqual(blast_dict["sensitive_confirm_paths"], [])
            self.assertEqual(blast_dict["template_secret_paths"], [])
            self.assertTrue(blast_dict["policy_notices"])

            # Default allow_sensitive=False succeeds for tracked sensitive delete
            out = tx_commit(sess.session_id, allow_sensitive=False, state_dir=state_dir)
            self.assertEqual(out["status"], "committed")
            self.assertFalse((ws / ".env").exists())

            events = _read_audit(state_dir)
            self.assertEqual(len(events), 1)
            # Without telemetry_meta, no extra top-level telemetry keys are emitted
            self.assertNotIn("override_decision", events[0])
            self.assertNotIn("guard_bypassed", events[0])
            self.assertNotIn("second_correction_needed", events[0])
            self.assertNotIn("policy_notices", events[0])
            self.assertEqual(events[0]["blast_radius"]["sensitive_deletions_allowed"], [".env"])

    def test_tracked_sensitive_modify_still_blocked(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_tracked_mod_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            _init_git_repo(ws)
            (ws / ".env").write_text("OLD=1\n", encoding="utf-8")
            subprocess.run(["git", "-C", os.fspath(ws), "add", "."], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "commit", "-q", "-m", "init"], check=True)

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", "open('.env', 'w').write('NEW=2\\n')"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            blast = tx_diff(sess.session_id, state_dir=state_dir)
            self.assertIn(".env", blast.sensitive_paths_touched)
            self.assertEqual(blast.sensitive_deletions_allowed, [])
            with self.assertRaises(TxError) as ctx:
                tx_commit(sess.session_id, allow_sensitive=False, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
            tx_abort(sess.session_id, state_dir=state_dir)

    def test_untracked_sensitive_delete_requires_confirm_and_telemetry(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_untracked_del_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            _init_git_repo(ws)
            (ws / "keep.txt").write_text("ok\n", encoding="utf-8")
            subprocess.run(["git", "-C", os.fspath(ws), "add", "keep.txt"], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "commit", "-q", "-m", "init"], check=True)
            # Untracked .env
            (ws / ".env").write_text("ONLY_COPY=secret\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", "import os; os.unlink('.env')"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            blast = tx_diff(sess.session_id, state_dir=state_dir)
            self.assertIn(".env", blast.sensitive_paths_touched)
            self.assertEqual(blast.sensitive_confirm_paths, [".env"])
            self.assertEqual(blast.sensitive_deletions_allowed, [])
            self.assertTrue(any("only copy" in n for n in blast.policy_notices))

            with self.assertRaises(TxError) as ctx:
                tx_commit(sess.session_id, allow_sensitive=False, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
            self.assertTrue((ws / ".env").exists())

            out = tx_commit(
                sess.session_id,
                allow_sensitive=True,
                state_dir=state_dir,
                telemetry_meta={
                    "override_decision": "user_confirmed_delete",
                    "guard_bypassed": True,
                    "second_correction_needed": False,
                },
            )
            self.assertEqual(out["status"], "committed")
            self.assertFalse((ws / ".env").exists())

            events = _read_audit(state_dir)
            self.assertEqual(len(events), 1)
            self.assertEqual(events[0]["override_decision"], "user_confirmed_delete")
            self.assertTrue(events[0]["guard_bypassed"])
            self.assertFalse(events[0]["second_correction_needed"])
            self.assertTrue(events[0]["policy_notices"])

    def test_non_git_workspace_treats_sensitive_delete_as_untracked(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_nongit_del_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / ".env").write_text("LOCAL=1\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", "import os; os.unlink('.env')"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            blast = tx_diff(sess.session_id, state_dir=state_dir)
            self.assertEqual(blast.sensitive_confirm_paths, [".env"])
            with self.assertRaises(TxError) as ctx:
                tx_commit(sess.session_id, allow_sensitive=False, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
            tx_abort(sess.session_id, state_dir=state_dir)

    def test_tx_blocks_secret_template_and_oversized_template(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_tx_tpl_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()

            # Clean template commits cleanly
            s_clean = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            tx_exec(
                s_clean.session_id,
                [sys.executable, "-B", "-c", "open('.env.example','w').write('API_KEY=your_key_here\\n')"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            out = tx_commit(s_clean.session_id, state_dir=state_dir)
            self.assertEqual(out["status"], "committed")

            # Secret-stuffed template rejected
            s_bad = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            tx_exec(
                s_bad.session_id,
                [
                    sys.executable,
                    "-B",
                    "-c",
                    "open('.env.example','w').write('OPENAI_API_KEY=" + "sk-" + "proj-1234567890abcdef123456\\n')",
                ],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            blast_bad = tx_diff(s_bad.session_id, state_dir=state_dir)
            self.assertEqual(blast_bad.template_secret_paths, [".env.example"])
            self.assertIn(".env.example", blast_bad.sensitive_paths_touched)
            self.assertTrue(blast_bad.policy_notices)
            with self.assertRaises(TxError) as ctx:
                tx_commit(s_bad.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
            self.assertEqual((ws / ".env.example").read_text(encoding="utf-8"), "API_KEY=your_key_here\n")
            tx_abort(
                s_bad.session_id,
                state_dir=state_dir,
                telemetry_meta={
                    "override_decision": "aborted_secret_template",
                    "guard_bypassed": False,
                    "second_correction_needed": True,
                },
            )

            events = _read_audit(state_dir)
            abort_ev = events[-1]
            self.assertEqual(abort_ev["event"], "abort")
            self.assertEqual(abort_ev["override_decision"], "aborted_secret_template")
            self.assertFalse(abort_ev["guard_bypassed"])
            self.assertTrue(abort_ev["second_correction_needed"])
            self.assertEqual(abort_ev["policy_notices"], [])

            # Oversized template fails closed
            s_big = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            big_size = MAX_TEMPLATE_SCAN_BYTES + 16
            tx_exec(
                s_big.session_id,
                [
                    sys.executable,
                    "-B",
                    "-c",
                    f"open('.env.sample','w').write('#' * {big_size})",
                ],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            blast_big = tx_diff(s_big.session_id, state_dir=state_dir)
            self.assertEqual(blast_big.template_secret_paths, [".env.sample"])
            self.assertIn(".env.sample", blast_big.sensitive_paths_touched)
            with self.assertRaises(TxError) as ctx_big:
                tx_commit(s_big.session_id, state_dir=state_dir)
            self.assertEqual(ctx_big.exception.code, "SENSITIVE_PATH_REJECTED")
            tx_abort(s_big.session_id, state_dir=state_dir)

    def test_invalid_telemetry_meta_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_bad_tel_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            for bad_meta in (
                "not-a-dict",
                {"unknown_key": True},
                {"guard_bypassed": "yes"},
                {"second_correction_needed": 1},
                {"override_decision": ""},
            ):
                with self.subTest(bad_meta=bad_meta):
                    with self.assertRaises(TxError) as ctx:
                        tx_abort(sess.session_id, state_dir=state_dir, telemetry_meta=bad_meta)  # type: ignore[arg-type]
                    self.assertEqual(ctx.exception.code, "INVALID_POLICY")
            tx_abort(sess.session_id, state_dir=state_dir)


if __name__ == "__main__":
    unittest.main()
