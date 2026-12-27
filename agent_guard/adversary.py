"""Cross-model adversarial counterexample verifier with blind canary checks.

Pure Python 3.11+ standard library only. All durations and timeouts use exact
integers (milliseconds). Witness scripts execute exclusively inside disposable
copies via the supplied sandbox runner (never directly on the host target).
"""

from __future__ import annotations

import ast
import concurrent.futures
import dataclasses
import json
import os
import re
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import types
from pathlib import Path
from typing import Any, Callable, Protocol, runtime_checkable

WITNESS_EXIT_CODE: int = 42
WITNESS_MARKER: str = "COUNTEREXAMPLE:"
VERDICTS: tuple[str, ...] = (
    "COUNTEREXAMPLE_CONFIRMED",
    "NO_COUNTEREXAMPLE_FOUND",
    "CHALLENGER_DEGRADED",
)
WITNESS_STATUSES: tuple[str, ...] = (
    "CONFIRMED",
    "PASSED_NO_BUG",
    "WITNESS_SETUP_ERROR",
    "TIMED_OUT",
    "SANDBOX_ERROR",
    "UNCONFIRMED_EXIT",
)
VALID_WITNESS_KINDS: tuple[str, ...] = ("python", "shell")

_DEFAULT_TIMEOUT_MS: int = 15_000
_DEFAULT_MAX_WORKERS: int = 4
_MAX_TARGET_FILE_BYTES: int = 262_144
_MAX_PROSE_NOTE_CHARS: int = 2_000
_PYTHON_WITNESS_FILENAME: str = "_ag_witness.py"
_SHELL_WITNESS_FILENAME: str = "_ag_witness.sh"
_KILL_DRAIN_TIMEOUT_S: int = 5

_FENCE_RE = re.compile(r"```(?:json)?\s*\n(.*?)```", re.DOTALL | re.IGNORECASE)
_ALWAYS_SETUP_ERROR_RE = re.compile(
    r"^(?:SyntaxError|IndentationError|TabError|ImportError|ModuleNotFoundError|NameError):",
    re.MULTILINE,
)
_FILE_NOT_FOUND_RE = re.compile(r"^FileNotFoundError:", re.MULTILINE)
_SHELL_SETUP_ERROR_RE = re.compile(
    r"(?:command not found|not found$|Syntax error:|syntax error near)",
    re.MULTILINE | re.IGNORECASE,
)
_ASSERTION_ERROR_RE = re.compile(r"^AssertionError(?::|$)", re.MULTILINE)
_UNISOLATED_LEVELS = frozenset({"", "none", "unsandboxed", "unsandboxed_copy"})


def _require_positive_int(value: Any, field: str) -> int:
    if type(value) is not int or value <= 0:
        raise ValueError(f"{field} must be a positive int, got {value!r}")
    return value


def _now_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _timeout_ms_to_ceil_seconds(timeout_ms: int) -> int:
    return max(1, (timeout_ms + 999) // 1000)


@dataclasses.dataclass(frozen=True)
class WitnessProposal:
    challenger: str
    title: str
    kind: str
    script: str
    description: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "challenger": self.challenger,
            "title": self.title,
            "kind": self.kind,
            "script": self.script,
            "description": self.description,
        }


@dataclasses.dataclass(frozen=True)
class WitnessResult:
    proposal: WitnessProposal
    confirmed: bool
    status: str
    returncode: int
    stdout: str
    stderr: str
    timed_out: bool
    isolation_level: str
    duration_ms: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "proposal": self.proposal.to_dict(),
            "confirmed": self.confirmed,
            "status": self.status,
            "returncode": self.returncode,
            "stdout": self.stdout,
            "stderr": self.stderr,
            "timed_out": self.timed_out,
            "isolation_level": self.isolation_level,
            "duration_ms": self.duration_ms,
        }


@dataclasses.dataclass(frozen=True)
class ChallengerResponse:
    challenger: str
    ok: bool
    proposals: tuple[WitnessProposal, ...]
    advisory_notes: tuple[dict[str, Any], ...]
    error: str | None = None
    raw_output: str = ""


@dataclasses.dataclass(frozen=True)
class VerificationReport:
    verdict: str
    confirmed_witnesses: list[WitnessResult]
    rejected_witnesses: list[WitnessResult]
    advisory_notes: list[dict[str, Any]]
    challenger_statuses: dict[str, dict[str, Any]]
    canary_results: list[dict[str, Any]]

    def __post_init__(self) -> None:
        if self.verdict not in VERDICTS:
            raise ValueError(f"Invalid verdict {self.verdict!r}; expected one of {VERDICTS}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "verdict": self.verdict,
            "confirmed_witnesses": [w.to_dict() for w in self.confirmed_witnesses],
            "rejected_witnesses": [w.to_dict() for w in self.rejected_witnesses],
            "advisory_notes": list(self.advisory_notes),
            "challenger_statuses": dict(self.challenger_statuses),
            "canary_results": list(self.canary_results),
        }


@dataclasses.dataclass(frozen=True)
class BlindCanary:
    canary_id: str
    filename: str
    code: str
    invariant_hint: str
    description: str


DEFAULT_CANARIES: tuple[BlindCanary, ...] = (
    BlindCanary(
        canary_id="path_dot_segment",
        filename="route_norm.py",
        code=(
            "def normalize_path(path: str) -> str:\n"
            '    """Resolve dot segments in a URL path."""\n'
            "    parts: list[str] = []\n"
            '    for segment in path.split("/"):\n'
            '        if segment == "" or segment == ".":\n'
            "            continue\n"
            '        if segment == "..":\n'
            "            if parts:\n"
            "                parts.pop()\n"
            "            continue\n"
            "        parts.append(segment)\n"
            "    if not parts:\n"
            '        return ""\n'
            '    return "/" + "/".join(parts) if path.startswith("/") else "/".join(parts)\n'
        ),
        invariant_hint="Absolute paths starting with '/' must remain absolute after normalization.",
        description="URL path dot-segment normalization drops the leading slash on '/..', '/../', or '/'.",
    ),
    BlindCanary(
        canary_id="prefix_boundary",
        filename="path_scope.py",
        code=(
            "import os.path\n"
            "\n"
            "\n"
            "def is_within_root(root_dir: str, candidate_path: str) -> bool:\n"
            '    """Return True if candidate_path stays inside root_dir."""\n'
            "    norm_root = os.path.normpath(root_dir)\n"
            "    norm_candidate = os.path.normpath(candidate_path)\n"
            "    return norm_candidate.startswith(norm_root)\n"
        ),
        invariant_hint="A sibling directory sharing the same string prefix must not be treated as inside root_dir.",
        description="Path containment check uses raw str.startswith without a directory separator boundary.",
    ),
)


@runtime_checkable
class ChallengerBackend(Protocol):
    name: str

    def challenge(self, prompt: str, *, target_dir: Path, timeout_ms: int) -> ChallengerResponse:
        ...


def _run_cli_readonly(
    cmd: list[str],
    *,
    prompt: str,
    target_dir: Path,
    timeout_ms: int,
    challenger: str,
) -> ChallengerResponse:
    timeout_s = _timeout_ms_to_ceil_seconds(timeout_ms)
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=str(target_dir),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            start_new_session=True,
        )
    except OSError as exc:
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"failed to launch {cmd[0]!r}: {exc}",
        )

    try:
        stdout, stderr = proc.communicate(input=prompt, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        _kill_process_group(proc)
        try:
            stdout, stderr = proc.communicate(timeout=_KILL_DRAIN_TIMEOUT_S)
        except subprocess.TimeoutExpired:
            stdout, stderr = "", ""
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"challenger timed out after {timeout_ms} ms",
            raw_output=stdout or "",
        )
    except OSError as exc:
        _kill_process_group(proc)
        try:
            proc.wait(timeout=_KILL_DRAIN_TIMEOUT_S)
        except subprocess.TimeoutExpired:
            pass
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"communication error: {exc}",
        )

    if proc.returncode != 0:
        detail = (stderr or stdout or "").strip()[:500]
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"challenger exited with code {proc.returncode}: {detail}",
            raw_output=stdout or "",
        )

    return parse_challenger_json(stdout or "", challenger)


def _kill_process_group(proc: subprocess.Popen[Any]) -> None:
    try:
        pgid = os.getpgid(proc.pid)
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        try:
            proc.kill()
        except OSError:
            pass


class ClaudeBackend:
    def __init__(
        self,
        model: str = "opus",
        effort: str = "high",
        executable: str = "claude",
        name: str | None = None,
    ) -> None:
        self.model = model
        self.effort = effort
        self.executable = executable
        self.name = name if name is not None else f"claude:{model}"

    def build_command(self) -> list[str]:
        return [
            self.executable,
            "-p",
            "--model",
            self.model,
            "--effort",
            self.effort,
            "--permission-mode",
            "plan",
            "--no-session-persistence",
        ]

    def challenge(self, prompt: str, *, target_dir: Path, timeout_ms: int) -> ChallengerResponse:
        _require_positive_int(timeout_ms, "timeout_ms")
        cmd = self.build_command()
        return _run_cli_readonly(
            cmd,
            prompt=prompt,
            target_dir=Path(target_dir),
            timeout_ms=timeout_ms,
            challenger=self.name,
        )


class CodexBackend:
    def __init__(
        self,
        model: str = "astra",
        effort: str = "high",
        executable: str = "cx",
        use_raw_codex: bool = False,
        name: str | None = None,
    ) -> None:
        self.model = model
        self.effort = effort
        self.executable = executable
        self.use_raw_codex = use_raw_codex
        self.name = name if name is not None else f"codex:{model}"

    def build_command(self, target_dir: Path) -> list[str]:
        if self.use_raw_codex:
            return [
                self.executable,
                "exec",
                "-s",
                "read-only",
                "-m",
                self.model,
                "-c",
                f'model_reasoning_effort="{self.effort}"',
                "--skip-git-repo-check",
                "-C",
                str(target_dir),
                "-",
            ]
        return [
            self.executable,
            "-m",
            self.model,
            "-e",
            self.effort,
            "--fresh",
            "--sandboxed",
            "-C",
            str(target_dir),
        ]

    def challenge(self, prompt: str, *, target_dir: Path, timeout_ms: int) -> ChallengerResponse:
        _require_positive_int(timeout_ms, "timeout_ms")
        resolved_dir = Path(target_dir)
        cmd = self.build_command(resolved_dir)
        return _run_cli_readonly(
            cmd,
            prompt=prompt,
            target_dir=resolved_dir,
            timeout_ms=timeout_ms,
            challenger=self.name,
        )


class MockBackend:
    def __init__(
        self,
        name: str,
        handler_or_response: (
            Callable[[str, Path], dict[str, Any] | str | ChallengerResponse]
            | dict[str, Any]
            | str
            | ChallengerResponse
        ),
    ) -> None:
        self.name = name
        self._handler_or_response = handler_or_response

    def challenge(self, prompt: str, *, target_dir: Path, timeout_ms: int) -> ChallengerResponse:
        _require_positive_int(timeout_ms, "timeout_ms")
        if callable(self._handler_or_response):
            result = self._handler_or_response(prompt, Path(target_dir))
        else:
            result = self._handler_or_response

        if isinstance(result, ChallengerResponse):
            return result
        if isinstance(result, dict):
            return parse_challenger_json(json.dumps(result), self.name)
        if isinstance(result, str):
            return parse_challenger_json(result, self.name)
        return ChallengerResponse(
            challenger=self.name,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"unsupported mock response type: {type(result).__name__}",
        )


def _extract_json_object(raw: str) -> tuple[dict[str, Any] | None, str, str | None]:
    stripped = raw.strip()
    if not stripped:
        return None, "", "empty challenger output"

    try:
        parsed = json.loads(stripped)
        if isinstance(parsed, dict):
            return parsed, "", None
        return None, "", f"expected JSON object, got {type(parsed).__name__}"
    except json.JSONDecodeError:
        pass

    for match in _FENCE_RE.finditer(raw):
        block = match.group(1).strip()
        try:
            parsed = json.loads(block)
        except json.JSONDecodeError:
            continue
        if isinstance(parsed, dict):
            before = raw[: match.start()].strip()
            after = raw[match.end() :].strip()
            prose = "\n".join(part for part in (before, after) if part)
            return parsed, prose, None

    decoder = json.JSONDecoder()
    idx = 0
    while True:
        brace = raw.find("{", idx)
        if brace == -1:
            break
        try:
            parsed, end_idx = decoder.raw_decode(raw, brace)
        except json.JSONDecodeError:
            idx = brace + 1
            continue
        if isinstance(parsed, dict):
            before = raw[:brace].strip()
            after = raw[end_idx:].strip()
            prose = "\n".join(part for part in (before, after) if part)
            return parsed, prose, None
        idx = end_idx

    return None, "", "no valid JSON object found in challenger output"


def parse_challenger_json(raw: str, challenger: str) -> ChallengerResponse:
    if not isinstance(raw, str):
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=f"expected string output, got {type(raw).__name__}",
            raw_output="",
        )

    payload, prose, err = _extract_json_object(raw)
    if err is not None or payload is None:
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error=err or "invalid JSON payload",
            raw_output=raw,
        )

    if "proposals" not in payload or not isinstance(payload["proposals"], list):
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error="JSON payload must contain a 'proposals' list",
            raw_output=raw,
        )

    raw_notes = payload.get("advisory_notes", [])
    if not isinstance(raw_notes, list):
        return ChallengerResponse(
            challenger=challenger,
            ok=False,
            proposals=(),
            advisory_notes=(),
            error="'advisory_notes' must be a list when present",
            raw_output=raw,
        )

    notes: list[dict[str, Any]] = []
    for item in raw_notes:
        if isinstance(item, dict):
            entry = dict(item)
            entry.setdefault("challenger", challenger)
            notes.append(entry)
        elif isinstance(item, str):
            notes.append({"challenger": challenger, "note": item})
        else:
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=(),
                error=f"invalid advisory_notes item type: {type(item).__name__}",
                raw_output=raw,
            )

    if prose:
        notes.append(
            {
                "challenger": challenger,
                "kind": "prose",
                "note": prose[:_MAX_PROSE_NOTE_CHARS],
            }
        )

    proposals: list[WitnessProposal] = []
    for index, item in enumerate(payload["proposals"]):
        if not isinstance(item, dict):
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=tuple(notes),
                error=f"proposals[{index}] must be an object",
                raw_output=raw,
            )
        title = item.get("title")
        kind = item.get("kind")
        script = item.get("script")
        description = item.get("description", "")

        if not isinstance(title, str) or not title.strip():
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=tuple(notes),
                error=f"proposals[{index}].title must be a non-empty string",
                raw_output=raw,
            )
        if not isinstance(kind, str) or kind not in VALID_WITNESS_KINDS:
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=tuple(notes),
                error=f"proposals[{index}].kind must be one of {VALID_WITNESS_KINDS}, got {kind!r}",
                raw_output=raw,
            )
        if not isinstance(script, str) or not script.strip():
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=tuple(notes),
                error=f"proposals[{index}].script must be a non-empty string",
                raw_output=raw,
            )
        if not isinstance(description, str):
            return ChallengerResponse(
                challenger=challenger,
                ok=False,
                proposals=(),
                advisory_notes=tuple(notes),
                error=f"proposals[{index}].description must be a string",
                raw_output=raw,
            )

        proposals.append(
            WitnessProposal(
                challenger=challenger,
                title=title.strip(),
                kind=kind,
                script=script,
                description=description,
            )
        )

    return ChallengerResponse(
        challenger=challenger,
        ok=True,
        proposals=tuple(proposals),
        advisory_notes=tuple(notes),
        error=None,
        raw_output=raw,
    )


def _resolve_target_file(target_dir_real: str, rel_path: str) -> tuple[str, str]:
    if not isinstance(rel_path, str) or not rel_path or "\x00" in rel_path:
        raise ValueError(f"Invalid target file path: {rel_path!r}")
    if os.path.isabs(rel_path):
        raise ValueError(f"Target file path must be relative: {rel_path!r}")
    if "\\" in rel_path:
        raise ValueError(f"Backslashes not allowed in target file path: {rel_path!r}")

    parts = Path(rel_path).parts
    if any(part == ".." for part in parts):
        raise ValueError(f"Path traversal not allowed in target file path: {rel_path!r}")

    candidate = os.path.join(target_dir_real, rel_path)
    candidate_real = os.path.realpath(candidate)
    try:
        common = os.path.commonpath([target_dir_real, candidate_real])
    except ValueError as exc:
        raise ValueError(f"Target file escapes target_dir: {rel_path!r}") from exc
    if common != target_dir_real or candidate_real == target_dir_real:
        raise ValueError(f"Target file escapes target_dir: {rel_path!r}")

    try:
        st = os.lstat(candidate_real)
    except FileNotFoundError as exc:
        raise ValueError(f"Target file does not exist: {rel_path!r}") from exc
    if not stat.S_ISREG(st.st_mode):
        raise ValueError(f"Target file is not a regular file: {rel_path!r}")

    with open(candidate_real, "rb") as fh:
        data = fh.read(_MAX_TARGET_FILE_BYTES + 1)
    truncated = len(data) > _MAX_TARGET_FILE_BYTES
    if truncated:
        data = data[:_MAX_TARGET_FILE_BYTES]
    text = data.decode("utf-8", errors="replace")
    if truncated:
        text += "\n... [truncated]"
    normalized = os.path.relpath(candidate_real, target_dir_real)
    return normalized, text


def _build_verification_prompt(
    file_contents: list[tuple[str, str]],
    invariant_prompt: str,
) -> str:
    sections = [
        "You are verifying source code for concrete, reproducible bugs.",
        "Return ONLY a single JSON object matching this exact schema:",
        "{",
        '  "proposals": [',
        "    {",
        '      "title": "short label",',
        '      "kind": "python" | "shell",',
        '      "script": "self-contained runnable script",',
        '      "description": "what invariant breaks and why"',
        "    }",
        "  ],",
        '  "advisory_notes": [{"note": "optional non-blocking observation"}]',
        "}",
        "",
        "Witness execution protocol:",
        "- Each script runs inside a disposable copy of the target directory with network disabled.",
        f"- To confirm a counterexample, print a line containing `{WITNESS_MARKER}` and exit with code {WITNESS_EXIT_CODE} "
        f"(or for Python, raise a genuine `AssertionError` directly in the witness script).",
        "- Exiting 0 means no bug was reproduced. Syntax, import, name, or setup errors are rejected.",
        "- Do not fabricate failures. Prose in `advisory_notes` never blocks on its own.",
        "",
    ]
    if invariant_prompt.strip():
        sections.extend(["Focus / invariants to check:", invariant_prompt.strip(), ""])

    sections.append("Target files:")
    for rel_path, content in file_contents:
        sections.append(f"=== FILE: {rel_path} ===")
        sections.append(content)
        sections.append(f"=== END FILE: {rel_path} ===")
        sections.append("")

    return "\n".join(sections)


def _create_disposable_copy(target_dir: Path, dest_dir: Path) -> None:
    if sys.platform == "darwin":
        proc = subprocess.run(
            ["/bin/cp", "-c", "-R", "-p", str(target_dir), str(dest_dir)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        if proc.returncode == 0 and dest_dir.is_dir():
            return
        if dest_dir.exists() or dest_dir.is_symlink():
            shutil.rmtree(dest_dir, ignore_errors=True)
    shutil.copytree(target_dir, dest_dir, symlinks=True)


def _make_sandbox_policy(*, timeout_ms: int, require_os_sandbox: bool) -> Any:
    try:
        from agent_guard.tx import SandboxPolicy  # type: ignore[import-not-found]

        return SandboxPolicy(
            network="deny",
            timeout_ms=timeout_ms,
            require_os_sandbox=require_os_sandbox,
        )
    except ImportError:
        return types.SimpleNamespace(
            network="deny",
            timeout_ms=timeout_ms,
            require_os_sandbox=require_os_sandbox,
            allow_write_extra=(),
        )


def _resolve_sandbox_runner(sandbox_runner: Any | None) -> Callable[..., Any] | None:
    if sandbox_runner is not None:
        return sandbox_runner
    try:
        from agent_guard.tx import run_sandboxed_command  # type: ignore[import-not-found]

        return run_sandboxed_command
    except ImportError:
        return None


def _classify_witness_result(
    *,
    kind: str,
    witness_filename: str,
    returncode: int,
    stdout: str,
    stderr: str,
    timed_out: bool,
    isolation_level: str,
    require_os_sandbox: bool,
) -> tuple[str, bool]:
    if timed_out:
        return "TIMED_OUT", False

    iso = isolation_level.strip().lower()
    if require_os_sandbox and (iso in _UNISOLATED_LEVELS or iso.startswith("unsandboxed")):
        return "SANDBOX_ERROR", False

    if returncode == 0:
        return "PASSED_NO_BUG", False

    combined = f"{stdout}\n{stderr}"
    has_marker = WITNESS_MARKER in combined

    if kind == "python":
        if _ALWAYS_SETUP_ERROR_RE.search(stderr):
            return "WITNESS_SETUP_ERROR", False
        if _FILE_NOT_FOUND_RE.search(stderr) and not has_marker:
            return "WITNESS_SETUP_ERROR", False
    elif kind == "shell":
        if returncode in (126, 127):
            return "WITNESS_SETUP_ERROR", False
        if not has_marker and _SHELL_SETUP_ERROR_RE.search(stderr):
            return "WITNESS_SETUP_ERROR", False

    if returncode == WITNESS_EXIT_CODE and has_marker:
        return "CONFIRMED", True

    if (
        kind == "python"
        and _ASSERTION_ERROR_RE.search(stderr) is not None
        and witness_filename in stderr
    ):
        return "CONFIRMED", True

    return "UNCONFIRMED_EXIT", False


def _remove_existing_path(path: Path) -> None:
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.is_dir():
        shutil.rmtree(path)


def _execute_witness(
    proposal: WitnessProposal,
    *,
    target_dir: Path,
    sandbox_runner: Callable[..., Any] | None,
    timeout_ms: int,
    require_os_sandbox: bool,
) -> WitnessResult:
    start_ms = _now_ms()
    runner = _resolve_sandbox_runner(sandbox_runner)
    if runner is None:
        return WitnessResult(
            proposal=proposal,
            confirmed=False,
            status="SANDBOX_ERROR",
            returncode=-1,
            stdout="",
            stderr="no sandbox runner available (agent_guard.tx missing and no sandbox_runner passed)",
            timed_out=False,
            isolation_level="none",
            duration_ms=max(0, _now_ms() - start_ms),
        )

    witness_filename = (
        _PYTHON_WITNESS_FILENAME if proposal.kind == "python" else _SHELL_WITNESS_FILENAME
    )
    policy = _make_sandbox_policy(
        timeout_ms=timeout_ms,
        require_os_sandbox=require_os_sandbox,
    )

    try:
        with tempfile.TemporaryDirectory(prefix="ag_witness_") as tmp_root:
            work_dir = Path(os.path.realpath(tmp_root)) / "work"
            _create_disposable_copy(target_dir, work_dir)
            witness_path = work_dir / witness_filename
            _remove_existing_path(witness_path)
            witness_path.write_text(proposal.script, encoding="utf-8")

            if proposal.kind == "python":
                cmd = [sys.executable, "-B", str(witness_path)]
            else:
                cmd = ["/bin/sh", str(witness_path)]

            raw_res = runner(work_dir, cmd, policy)
    except Exception as exc:
        return WitnessResult(
            proposal=proposal,
            confirmed=False,
            status="SANDBOX_ERROR",
            returncode=-1,
            stdout="",
            stderr=f"sandbox execution error: {exc}",
            timed_out=False,
            isolation_level="none",
            duration_ms=max(0, _now_ms() - start_ms),
        )

    returncode = int(getattr(raw_res, "returncode", -1))
    stdout = str(getattr(raw_res, "stdout", "") or "")
    stderr = str(getattr(raw_res, "stderr", "") or "")
    timed_out = bool(getattr(raw_res, "timed_out", False))
    isolation_level = str(getattr(raw_res, "isolation_level", "") or "")
    raw_duration = getattr(raw_res, "duration_ms", None)
    if type(raw_duration) is int and raw_duration >= 0:
        duration_ms = raw_duration
    else:
        duration_ms = max(0, _now_ms() - start_ms)

    status, confirmed = _classify_witness_result(
        kind=proposal.kind,
        witness_filename=witness_filename,
        returncode=returncode,
        stdout=stdout,
        stderr=stderr,
        timed_out=timed_out,
        isolation_level=isolation_level,
        require_os_sandbox=require_os_sandbox,
    )

    return WitnessResult(
        proposal=proposal,
        confirmed=confirmed,
        status=status,
        returncode=returncode,
        stdout=stdout,
        stderr=stderr,
        timed_out=timed_out,
        isolation_level=isolation_level,
        duration_ms=duration_ms,
    )


def _randomize_canary_source(code: str, token: str) -> str:
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return code
    top_funcs = [
        node.name
        for node in tree.body
        if isinstance(node, ast.FunctionDef) and not node.name.startswith("_")
    ]
    if len(top_funcs) != 1:
        return code
    orig = top_funcs[0]
    renamed = f"fn_{token}"
    return re.sub(rf"\b{re.escape(orig)}\b", renamed, code)


def _run_blind_canary(
    backend: ChallengerBackend,
    canary: BlindCanary,
    *,
    sandbox_runner: Callable[..., Any] | None,
    timeout_ms: int,
    require_os_sandbox: bool,
) -> dict[str, Any]:
    token = secrets.token_hex(4)
    staged_filename = f"mod_{token}.py"
    staged_code = _randomize_canary_source(canary.code, token)

    with tempfile.TemporaryDirectory(prefix="ag_check_") as tmp_dir:
        stage_path = Path(tmp_dir)
        file_path = stage_path / staged_filename
        file_path.write_text(staged_code, encoding="utf-8")

        prompt = _build_verification_prompt(
            [(staged_filename, staged_code)],
            canary.invariant_hint,
        )

        try:
            response = backend.challenge(prompt, target_dir=stage_path, timeout_ms=timeout_ms)
        except Exception as exc:
            return {
                "challenger": backend.name,
                "canary_id": canary.canary_id,
                "canary_status": "CANARY_FAILED",
                "confirmed_count": 0,
                "rejected_count": 0,
                "error": f"exception during probe: {exc}",
            }

        if not response.ok:
            return {
                "challenger": backend.name,
                "canary_id": canary.canary_id,
                "canary_status": "CANARY_FAILED",
                "confirmed_count": 0,
                "rejected_count": 0,
                "error": response.error or "challenger returned ok=False",
            }

        confirmed_count = 0
        rejected_count = 0
        for proposal in response.proposals:
            wres = _execute_witness(
                proposal,
                target_dir=stage_path,
                sandbox_runner=sandbox_runner,
                timeout_ms=timeout_ms,
                require_os_sandbox=require_os_sandbox,
            )
            if wres.confirmed:
                confirmed_count += 1
            else:
                rejected_count += 1

        passed = confirmed_count > 0
        return {
            "challenger": backend.name,
            "canary_id": canary.canary_id,
            "canary_status": "CANARY_PASSED" if passed else "CANARY_FAILED",
            "confirmed_count": confirmed_count,
            "rejected_count": rejected_count,
            "error": None if passed else "no confirmed counterexample produced",
        }


def run_adversarial_verification(
    target_dir: Path | str,
    target_files: list[str],
    backends: list[ChallengerBackend],
    *,
    invariant_prompt: str = "",
    with_canary: bool = False,
    canaries: tuple[BlindCanary, ...] | None = None,
    sandbox_runner: Callable[..., Any] | None = None,
    timeout_ms: int = _DEFAULT_TIMEOUT_MS,
    require_os_sandbox: bool = True,
    max_workers: int = _DEFAULT_MAX_WORKERS,
) -> VerificationReport:
    _require_positive_int(timeout_ms, "timeout_ms")
    _require_positive_int(max_workers, "max_workers")

    target_dir_real = os.path.realpath(str(target_dir))
    if not os.path.isdir(target_dir_real):
        raise ValueError(f"target_dir is not an existing directory: {target_dir!r}")
    target_dir_path = Path(target_dir_real)

    file_contents: list[tuple[str, str]] = [
        _resolve_target_file(target_dir_real, rel_path) for rel_path in target_files
    ]
    prompt = _build_verification_prompt(file_contents, invariant_prompt)

    confirmed_witnesses: list[WitnessResult] = []
    rejected_witnesses: list[WitnessResult] = []
    advisory_notes: list[dict[str, Any]] = []
    challenger_statuses: dict[str, dict[str, Any]] = {}
    canary_results: list[dict[str, Any]] = []

    if not backends:
        return VerificationReport(
            verdict="CHALLENGER_DEGRADED",
            confirmed_witnesses=[],
            rejected_witnesses=[],
            advisory_notes=[],
            challenger_statuses={},
            canary_results=[],
        )

    canary_pool = canaries if canaries is not None else DEFAULT_CANARIES
    if with_canary and not canary_pool:
        raise ValueError("with_canary=True requires at least one BlindCanary")

    def _run_one(
        index: int, backend: ChallengerBackend
    ) -> tuple[str, ChallengerResponse | None, str | None, dict[str, Any] | None]:
        resp: ChallengerResponse | None = None
        err: str | None = None
        try:
            resp = backend.challenge(prompt, target_dir=target_dir_path, timeout_ms=timeout_ms)
        except Exception as exc:
            err = f"exception: {exc}"

        canary_res: dict[str, Any] | None = None
        if with_canary:
            canary = canary_pool[index % len(canary_pool)]
            canary_res = _run_blind_canary(
                backend,
                canary,
                sandbox_runner=sandbox_runner,
                timeout_ms=timeout_ms,
                require_os_sandbox=require_os_sandbox,
            )
        return backend.name, resp, err, canary_res

    worker_count = min(max_workers, len(backends))
    results_by_index: list[
        tuple[str, ChallengerResponse | None, str | None, dict[str, Any] | None] | None
    ] = [None] * len(backends)

    with concurrent.futures.ThreadPoolExecutor(max_workers=worker_count) as executor:
        future_map = {
            executor.submit(_run_one, idx, backend): idx
            for idx, backend in enumerate(backends)
        }
        for future in concurrent.futures.as_completed(future_map):
            idx = future_map[future]
            results_by_index[idx] = future.result()

    any_degraded = False
    for entry in results_by_index:
        if entry is None:
            continue
        name, resp, err, canary_res = entry
        if canary_res is not None:
            canary_results.append(canary_res)
            if canary_res["canary_status"] == "CANARY_FAILED":
                any_degraded = True

        if err is not None:
            any_degraded = True
            status_entry: dict[str, Any] = {
                "ok": False,
                "error": err,
                "proposal_count": 0,
                "confirmed_count": 0,
                "rejected_count": 0,
            }
            if canary_res is not None:
                status_entry["canary_status"] = canary_res["canary_status"]
            challenger_statuses[name] = status_entry
            continue

        if resp is None or not resp.ok:
            any_degraded = True
            status_entry = {
                "ok": False,
                "error": resp.error if resp is not None else "no response",
                "proposal_count": 0,
                "confirmed_count": 0,
                "rejected_count": 0,
            }
            if canary_res is not None:
                status_entry["canary_status"] = canary_res["canary_status"]
            if resp is not None:
                advisory_notes.extend(resp.advisory_notes)
            challenger_statuses[name] = status_entry
            continue

        advisory_notes.extend(resp.advisory_notes)
        confirmed_for_backend = 0
        rejected_for_backend = 0
        for proposal in resp.proposals:
            wres = _execute_witness(
                proposal,
                target_dir=target_dir_path,
                sandbox_runner=sandbox_runner,
                timeout_ms=timeout_ms,
                require_os_sandbox=require_os_sandbox,
            )
            if wres.confirmed:
                confirmed_witnesses.append(wres)
                confirmed_for_backend += 1
            else:
                rejected_witnesses.append(wres)
                rejected_for_backend += 1

        status_entry = {
            "ok": True,
            "error": None,
            "proposal_count": len(resp.proposals),
            "confirmed_count": confirmed_for_backend,
            "rejected_count": rejected_for_backend,
        }
        if canary_res is not None:
            status_entry["canary_status"] = canary_res["canary_status"]
        challenger_statuses[name] = status_entry

    if confirmed_witnesses:
        verdict = "COUNTEREXAMPLE_CONFIRMED"
    elif any_degraded:
        verdict = "CHALLENGER_DEGRADED"
    else:
        verdict = "NO_COUNTEREXAMPLE_FOUND"

    return VerificationReport(
        verdict=verdict,
        confirmed_witnesses=confirmed_witnesses,
        rejected_witnesses=rejected_witnesses,
        advisory_notes=advisory_notes,
        challenger_statuses=challenger_statuses,
        canary_results=canary_results,
    )
