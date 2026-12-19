#!/usr/bin/env python3
"""Repaired pure-stdlib Python AST risk extractor for L5 II-B v3 (W1).

Fixes the confirmed v1/v2 extractor defect where non-network ``dict.get()``,
``os.environ.get()``, ``headers.get()``, and ``cfg.get()`` calls were
misclassified as ``net_ssrf_sink``.

Pure Python 3 stdlib; zero float literals; zero float() calls; zero bare
asserts; python3 -B -O safe.
"""

from __future__ import annotations

import ast
from typing import Any

HIGH_SINGLETON_CATS = frozenset({"auth_guard_delta", "exec_deser_sink", "sql_tmpl_sink"})

HTTP_MODULES = frozenset({"requests", "httpx"})
HTTP_METHODS = frozenset({"get", "post", "put", "delete", "head", "patch", "request", "stream"})
HTTP_CLIENT_CLASSES = frozenset({"Client", "AsyncClient", "Session", "ClientSession"})
URLLIB_REQ_FUNCS = frozenset({"urlopen", "Request", "urlretrieve"})
HTTP_CLIENT_CONNS = frozenset({"HTTPConnection", "HTTPSConnection"})
SOCKET_NET_FUNCS = frozenset({"create_connection", "socket"})

SQL_MODULE_NAMES = frozenset({"sqlite3", "psycopg2", "pymysql", "mysql", "asyncpg", "sqlalchemy"})
SQL_EXEC_METHODS = frozenset({"execute", "executemany", "executescript"})
PATH_OS_FUNCS = frozenset({"open", "remove", "unlink", "rmdir", "rename", "replace", "makedirs"})
PATH_SHUTIL_FUNCS = frozenset({"rmtree", "copy", "copy2", "copyfile", "move"})
TAINT_PARAM_HINTS = frozenset(
    {
        "url",
        "uri",
        "endpoint",
        "target",
        "host",
        "path",
        "filepath",
        "filename",
        "file_path",
        "cmd",
        "command",
        "query",
        "sql",
        "data",
        "payload",
        "body",
        "request",
        "req",
        "user_input",
        "raw",
        "param",
        "params",
    }
)


def _attr_chain(node: ast.AST) -> list[str]:
    """Return dotted attribute chain for Name/Attribute nodes, else empty list."""
    parts: list[str] = []
    cur: ast.AST = node
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        parts.reverse()
        return parts
    return []


def _collect_bindings(tree: ast.AST) -> dict[str, Any]:
    """Collect module/symbol import aliases and bound HTTP/SQL client variables."""
    mod_aliases: dict[str, str] = {}
    sym_aliases: dict[str, str] = {}
    http_client_vars: set[str] = set()
    sql_conn_vars: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                bound = alias.asname or alias.name.split(".")[0]
                full = alias.name if alias.asname else alias.name.split(".")[0]
                mod_aliases[bound] = full
        elif isinstance(node, ast.ImportFrom):
            base = node.module or ""
            for alias in node.names:
                bound = alias.asname or alias.name
                sym_aliases[bound] = f"{base}.{alias.name}" if base else alias.name

    def _resolve_chain(chain: list[str]) -> str:
        if not chain:
            return ""
        head = chain[0]
        if head in sym_aliases:
            return ".".join([sym_aliases[head]] + chain[1:])
        if head in mod_aliases:
            return ".".join([mod_aliases[head]] + chain[1:])
        return ".".join(chain)

    # First pass: direct client/session/connection bindings (supports `with ... as s:`).
    def _maybe_bind_target(target: ast.AST, value: ast.AST) -> None:
        if not isinstance(target, ast.Name) or not isinstance(value, ast.Call):
            return
        resolved = _resolve_chain(_attr_chain(value.func))
        if not resolved:
            return
        leaf = resolved.split(".")[-1]
        if (
            resolved.startswith("requests.Session")
            or resolved.startswith("httpx.Client")
            or resolved.startswith("httpx.AsyncClient")
            or resolved.startswith("aiohttp.ClientSession")
            or resolved.startswith("http.client.HTTPConnection")
            or resolved.startswith("http.client.HTTPSConnection")
            or (leaf in HTTP_CLIENT_CLASSES and resolved.split(".")[0] in {"requests", "httpx", "aiohttp"})
            or (leaf in HTTP_CLIENT_CONNS and resolved.startswith("http.client"))
        ):
            http_client_vars.add(target.id)
        if resolved.split(".")[0] in SQL_MODULE_NAMES and leaf in {"connect", "cursor"}:
            sql_conn_vars.add(target.id)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                _maybe_bind_target(tgt, node.value)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            _maybe_bind_target(node.target, node.value)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if item.optional_vars is not None:
                    _maybe_bind_target(item.optional_vars, item.context_expr)

    # Second pass: cursors created from known SQL connections (`cur = conn.cursor()`).
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Call):
            chain = _attr_chain(node.value.func)
            if len(chain) == 2 and chain[0] in sql_conn_vars and chain[1] == "cursor":
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name):
                        sql_conn_vars.add(tgt.id)

    return {
        "mod_aliases": mod_aliases,
        "sym_aliases": sym_aliases,
        "http_client_vars": http_client_vars,
        "sql_conn_vars": sql_conn_vars,
        "resolve_chain": _resolve_chain,
    }


def _names_in_expr(node: ast.AST) -> set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


def _is_dynamic_sql_arg(arg: ast.AST) -> bool:
    if isinstance(arg, ast.JoinedStr):
        return True
    if isinstance(arg, ast.BinOp) and isinstance(arg.op, (ast.Add, ast.Mod)):
        return True
    if isinstance(arg, ast.Call) and isinstance(arg.func, ast.Attribute) and arg.func.attr == "format":
        return True
    return False


def _is_safe_yaml_loader(call: ast.Call, resolve_chain: Any) -> bool:
    for kw in call.keywords:
        if kw.arg == "Loader":
            resolved = resolve_chain(_attr_chain(kw.value))
            leaf = resolved.split(".")[-1]
            if leaf in {"SafeLoader", "CSafeLoader", "BaseLoader", "CBaseLoader"}:
                return True
    return False


def _has_true_shell_kw(call: ast.Call) -> bool:
    for kw in call.keywords:
        if kw.arg == "shell" and isinstance(kw.value, ast.Constant) and kw.value.value is True:
            return True
    return False


def _is_net_ssrf_call(call: ast.Call, bindings: dict[str, Any]) -> bool:
    """Return True strictly for genuine HTTP/network calls, never dict/mapping .get()."""
    chain = _attr_chain(call.func)
    if not chain:
        return False
    resolve_chain = bindings["resolve_chain"]
    http_client_vars: set[str] = bindings["http_client_vars"]

    # Bound HTTP client/session variable: e.g. `session.get(url)`, `conn.request("GET", path)`.
    if len(chain) == 2 and chain[0] in http_client_vars and chain[1] in HTTP_METHODS:
        return True

    resolved = resolve_chain(chain)
    parts = resolved.split(".")
    if len(parts) == 2 and parts[0] in HTTP_MODULES and parts[1] in HTTP_METHODS:
        return True
    if len(parts) == 3 and parts[0] == "urllib" and parts[1] == "request" and parts[2] in URLLIB_REQ_FUNCS:
        return True
    if len(parts) == 3 and parts[0] == "http" and parts[1] == "client" and parts[2] in HTTP_CLIENT_CONNS:
        return True
    if len(parts) == 2 and parts[0] == "socket" and parts[1] in SOCKET_NET_FUNCS:
        return True
    return False


def _is_exec_deser_call(call: ast.Call, bindings: dict[str, Any]) -> bool:
    chain = _attr_chain(call.func)
    if not chain:
        return False
    resolve_chain = bindings["resolve_chain"]
    resolved = resolve_chain(chain)
    parts = resolved.split(".")
    if len(parts) == 1 and parts[0] in {"eval", "exec"}:
        return True
    if len(parts) == 2 and parts[0] in {"pickle", "marshal", "dill"} and parts[1] in {"load", "loads"}:
        return True
    if len(parts) == 2 and parts[0] == "yaml" and parts[1] == "load":
        return not _is_safe_yaml_loader(call, resolve_chain)
    if len(parts) == 2 and parts[0] == "os" and parts[1] in {"system", "popen"}:
        return True
    if len(parts) == 2 and parts[0] == "subprocess" and parts[1] in {"run", "Popen", "call", "check_output", "check_call"}:
        return _has_true_shell_kw(call)
    return False


def _is_sql_tmpl_call(call: ast.Call, bindings: dict[str, Any]) -> bool:
    chain = _attr_chain(call.func)
    if not chain or not call.args:
        return False
    method = chain[-1]
    if method not in SQL_EXEC_METHODS:
        return False
    # Accept calls on tracked SQL connections/cursors or names ending with common db handles.
    sql_conn_vars: set[str] = bindings["sql_conn_vars"]
    receiver = chain[0]
    if receiver not in sql_conn_vars and receiver not in {"cursor", "cur", "conn", "db", "session"}:
        return False
    return _is_dynamic_sql_arg(call.args[0])


def _is_path_fs_call(call: ast.Call, bindings: dict[str, Any]) -> bool:
    chain = _attr_chain(call.func)
    if not chain or not call.args:
        return False
    resolve_chain = bindings["resolve_chain"]
    resolved = resolve_chain(chain)
    parts = resolved.split(".")
    first_arg = call.args[0]
    is_literal = isinstance(first_arg, ast.Constant) and isinstance(first_arg.value, (str, bytes))
    if len(parts) == 1 and parts[0] == "open" and not is_literal:
        return True
    if len(parts) == 2 and parts[0] == "os" and parts[1] in PATH_OS_FUNCS and not is_literal:
        return True
    if len(parts) == 2 and parts[0] == "shutil" and parts[1] in PATH_SHUTIL_FUNCS and not is_literal:
        return True
    if len(parts) == 2 and parts[0] == "pathlib" and parts[1] == "Path" and not is_literal:
        return True
    return False


def _collect_tainted_vars(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    tainted: set[str] = set()
    args = func_node.args
    all_args = list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs)
    for arg in all_args:
        if arg.arg in TAINT_PARAM_HINTS or any(arg.arg.endswith(f"_{h}") for h in TAINT_PARAM_HINTS):
            tainted.add(arg.arg)
    # Propagate simple intra-procedural assignments (`x = f(tainted)`).
    changed = True
    while changed:
        changed = False
        for node in ast.walk(func_node):
            if isinstance(node, ast.Assign):
                if _names_in_expr(node.value) & tainted:
                    for tgt in node.targets:
                        if isinstance(tgt, ast.Name) and tgt.id not in tainted:
                            tainted.add(tgt.id)
                            changed = True
            elif isinstance(node, ast.AnnAssign) and node.value is not None and isinstance(node.target, ast.Name):
                if (_names_in_expr(node.value) & tainted) and node.target.id not in tainted:
                    tainted.add(node.target.id)
                    changed = True
    return tainted


def compute_risk_tier(categories: list[str] | set[str]) -> str:
    cats = set(categories)
    if len(cats) >= 2 or bool(cats & HIGH_SINGLETON_CATS):
        return "high"
    if len(cats) == 1:
        return "medium"
    return "low"


def extract_python_ast_risk(source: str, *, removed_guard_hint: bool = False) -> dict[str, Any]:
    """Extract repaired W1 AST risk categories and tier from Python source text."""
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return {
            "parse_ok": False,
            "error": str(exc),
            "risk_categories": [],
            "risk_tier": "low",
            "guard_removed": bool(removed_guard_hint),
            "evidence": {},
        }

    bindings = _collect_bindings(tree)
    cats: set[str] = set()
    evidence: dict[str, list[str]] = {}

    def _record(cat: str, detail: str) -> None:
        cats.add(cat)
        evidence.setdefault(cat, []).append(detail)

    if removed_guard_hint:
        _record("auth_guard_delta", "removed_guard_hint")

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            chain_str = ".".join(_attr_chain(node.func)) or "<expr>"
            if _is_net_ssrf_call(node, bindings):
                _record("net_ssrf_sink", f"L{getattr(node, 'lineno', 0)}:{chain_str}")
            if _is_exec_deser_call(node, bindings):
                _record("exec_deser_sink", f"L{getattr(node, 'lineno', 0)}:{chain_str}")
            if _is_sql_tmpl_call(node, bindings):
                _record("sql_tmpl_sink", f"L{getattr(node, 'lineno', 0)}:{chain_str}")
            if _is_path_fs_call(node, bindings):
                _record("path_fs_sink", f"L{getattr(node, 'lineno', 0)}:{chain_str}")

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            tainted = _collect_tainted_vars(node)
            if not tainted:
                continue
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    is_sink = (
                        _is_net_ssrf_call(sub, bindings)
                        or _is_exec_deser_call(sub, bindings)
                        or _is_sql_tmpl_call(sub, bindings)
                        or _is_path_fs_call(sub, bindings)
                    )
                    if not is_sink:
                        continue
                    arg_names: set[str] = set()
                    for a in sub.args:
                        arg_names |= _names_in_expr(a)
                    for kw in sub.keywords:
                        arg_names |= _names_in_expr(kw.value)
                    hit = sorted(arg_names & tainted)
                    if hit:
                        _record("taint_to_sink", f"{node.name}:L{getattr(sub, 'lineno', 0)}:{','.join(hit)}")

    sorted_cats = sorted(cats)
    return {
        "parse_ok": True,
        "risk_categories": sorted_cats,
        "risk_tier": compute_risk_tier(sorted_cats),
        "guard_removed": bool(removed_guard_hint),
        "evidence": {k: sorted(set(v)) for k, v in sorted(evidence.items())},
    }
