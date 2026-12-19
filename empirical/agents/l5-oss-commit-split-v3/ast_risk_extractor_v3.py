#!/usr/bin/env python3
"""Repaired pure-stdlib Python AST risk extractor for L5 II-B v3 (W1).

Fixes the confirmed v1/v2 extractor defect where non-network ``dict.get()``,
``os.environ.get()``, ``headers.get()``, and ``cfg.get()`` calls were
misclassified as ``net_ssrf_sink``.

Uses lexical scope tracking for bound HTTP/SQL client variables (so a binding
``s = requests.Session()`` in ``f()`` never leaks into ``g(s)``), handles
chained constructor calls (``requests.Session().get(url)``), avoids walking
into nested defs during taint/call analysis, and documents the bounded SQL
receiver heuristic when a connection originates outside the file.

Pure Python 3 stdlib; zero float literals; zero float() calls; zero bare
asserts; python3 -B -O safe.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from typing import Any, Callable

HIGH_SINGLETON_CATS = frozenset({"auth_guard_delta", "exec_deser_sink", "sql_tmpl_sink"})

HTTP_MODULES = frozenset({"requests", "httpx"})
HTTP_METHODS = frozenset({"get", "post", "put", "delete", "head", "patch", "request", "stream"})
HTTP_CLIENT_CLASSES = frozenset({"Client", "AsyncClient", "Session", "ClientSession"})
URLLIB_REQ_FUNCS = frozenset({"urlopen", "Request", "urlretrieve"})
HTTP_CLIENT_CONNS = frozenset({"HTTPConnection", "HTTPSConnection"})
SOCKET_NET_FUNCS = frozenset({"create_connection", "socket"})

SQL_MODULE_NAMES = frozenset({"sqlite3", "psycopg2", "pymysql", "mysql", "asyncpg", "sqlalchemy"})
SQL_EXEC_METHODS = frozenset({"execute", "executemany", "executescript"})
# Bounded parameter-name heuristic when SQL connection construction is outside
# the analyzed file. Intentionally excludes generic names like ``session`` so
# non-SQL objects do not trigger false positives.
SQL_FALLBACK_RECEIVERS = frozenset({"cursor", "cur", "conn", "db"})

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


@dataclass
class _Scope:
    mod_aliases: dict[str, str] = field(default_factory=dict)
    sym_aliases: dict[str, str] = field(default_factory=dict)
    http_client_vars: set[str] = field(default_factory=set)
    sql_conn_vars: set[str] = field(default_factory=set)

    def resolve_chain(self, chain: list[str]) -> str:
        if not chain:
            return ""
        head = chain[0]
        if head in self.sym_aliases:
            return ".".join([self.sym_aliases[head]] + chain[1:])
        if head in self.mod_aliases:
            return ".".join([self.mod_aliases[head]] + chain[1:])
        return ".".join(chain)

    def child_for_function(self, func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> "_Scope":
        """Create a child lexical scope, shadowing enclosing bindings on parameter names."""
        param_names = _function_param_names(func_node)
        return _Scope(
            mod_aliases=dict(self.mod_aliases),
            sym_aliases=dict(self.sym_aliases),
            http_client_vars=set(self.http_client_vars) - param_names,
            sql_conn_vars=set(self.sql_conn_vars) - param_names,
        )

    def child_for_class(self) -> "_Scope":
        return _Scope(
            mod_aliases=dict(self.mod_aliases),
            sym_aliases=dict(self.sym_aliases),
            http_client_vars=set(self.http_client_vars),
            sql_conn_vars=set(self.sql_conn_vars),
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


def _function_param_names(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    args = func_node.args
    names: set[str] = set()
    for a in list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs):
        names.add(a.arg)
    if args.vararg is not None:
        names.add(args.vararg.arg)
    if args.kwarg is not None:
        names.add(args.kwarg.arg)
    return names


def _iter_scope_nodes(stmts: list[ast.stmt]) -> list[ast.AST]:
    """Yield AST nodes belonging strictly to the current lexical scope (no nested defs/classes)."""
    out: list[ast.AST] = []
    stack: list[ast.AST] = list(stmts)
    while stack:
        node = stack.pop()
        out.append(node)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        stack.extend(ast.iter_child_nodes(node))
    return out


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


def _is_safe_yaml_loader(call: ast.Call, resolve_chain: Callable[[list[str]], str]) -> bool:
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


def _is_http_client_ctor_call(call: ast.Call, scope: _Scope) -> bool:
    resolved = scope.resolve_chain(_attr_chain(call.func))
    if not resolved:
        return False
    leaf = resolved.split(".")[-1]
    head = resolved.split(".")[0]
    return (
        resolved.startswith("requests.Session")
        or resolved.startswith("httpx.Client")
        or resolved.startswith("httpx.AsyncClient")
        or resolved.startswith("aiohttp.ClientSession")
        or resolved.startswith("http.client.HTTPConnection")
        or resolved.startswith("http.client.HTTPSConnection")
        or (leaf in HTTP_CLIENT_CLASSES and head in {"requests", "httpx", "aiohttp"})
        or (leaf in HTTP_CLIENT_CONNS and resolved.startswith("http.client"))
    )


def _is_sql_conn_ctor_call(call: ast.Call, scope: _Scope) -> bool:
    chain = _attr_chain(call.func)
    if len(chain) == 2 and chain[0] in scope.sql_conn_vars and chain[1] == "cursor":
        return True
    resolved = scope.resolve_chain(chain)
    if not resolved:
        return False
    leaf = resolved.split(".")[-1]
    head = resolved.split(".")[0]
    return head in SQL_MODULE_NAMES and leaf in {"connect", "cursor"}


def _apply_scope_import(node: ast.AST, scope: _Scope) -> None:
    if isinstance(node, ast.Import):
        for alias in node.names:
            bound = alias.asname or alias.name.split(".")[0]
            full = alias.name if alias.asname else alias.name.split(".")[0]
            scope.mod_aliases[bound] = full
    elif isinstance(node, ast.ImportFrom):
        base = node.module or ""
        for alias in node.names:
            bound = alias.asname or alias.name
            scope.sym_aliases[bound] = f"{base}.{alias.name}" if base else alias.name


def _apply_scope_binding(target: ast.AST, value: ast.AST, scope: _Scope) -> None:
    if not isinstance(target, ast.Name):
        return
    name = target.id
    if isinstance(value, ast.Call):
        if _is_http_client_ctor_call(value, scope):
            scope.http_client_vars.add(name)
            scope.sql_conn_vars.discard(name)
            return
        if _is_sql_conn_ctor_call(value, scope):
            scope.sql_conn_vars.add(name)
            scope.http_client_vars.discard(name)
            return
    # Reassignment to a non-client expression shadows any prior client binding.
    scope.http_client_vars.discard(name)
    scope.sql_conn_vars.discard(name)


def _is_net_ssrf_call(call: ast.Call, scope: _Scope) -> bool:
    """Return True strictly for genuine HTTP/network calls, never dict/mapping .get()."""
    # Chained constructor calls: e.g. `requests.Session().get(url)` or `httpx.Client().request(...)`.
    if (
        isinstance(call.func, ast.Attribute)
        and call.func.attr in HTTP_METHODS
        and isinstance(call.func.value, ast.Call)
        and _is_http_client_ctor_call(call.func.value, scope)
    ):
        return True

    chain = _attr_chain(call.func)
    if not chain:
        return False

    # Scoped HTTP client/session variable: e.g. `session.get(url)`, `conn.request("GET", path)`.
    if len(chain) == 2 and chain[0] in scope.http_client_vars and chain[1] in HTTP_METHODS:
        return True

    resolved = scope.resolve_chain(chain)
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


def _is_exec_deser_call(call: ast.Call, scope: _Scope) -> bool:
    chain = _attr_chain(call.func)
    if not chain:
        return False
    resolved = scope.resolve_chain(chain)
    parts = resolved.split(".")
    if len(parts) == 1 and parts[0] in {"eval", "exec"}:
        return True
    if len(parts) == 2 and parts[0] in {"pickle", "marshal", "dill"} and parts[1] in {"load", "loads"}:
        return True
    if len(parts) == 2 and parts[0] == "yaml" and parts[1] == "load":
        return not _is_safe_yaml_loader(call, scope.resolve_chain)
    if len(parts) == 2 and parts[0] == "os" and parts[1] in {"system", "popen"}:
        return True
    if len(parts) == 2 and parts[0] == "subprocess" and parts[1] in {"run", "Popen", "call", "check_output", "check_call"}:
        return _has_true_shell_kw(call)
    return False


def _is_sql_tmpl_call(call: ast.Call, scope: _Scope) -> bool:
    chain = _attr_chain(call.func)
    if not chain or not call.args:
        return False
    method = chain[-1]
    if method not in SQL_EXEC_METHODS:
        return False
    receiver = chain[0]
    if receiver not in scope.sql_conn_vars and receiver not in SQL_FALLBACK_RECEIVERS:
        return False
    return _is_dynamic_sql_arg(call.args[0])


def _is_path_fs_call(call: ast.Call, scope: _Scope) -> bool:
    chain = _attr_chain(call.func)
    if not chain or not call.args:
        return False
    resolved = scope.resolve_chain(chain)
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
    for name in _function_param_names(func_node):
        if name in TAINT_PARAM_HINTS or any(name.endswith(f"_{h}") for h in TAINT_PARAM_HINTS):
            tainted.add(name)
    # Propagate simple intra-procedural assignments within this function scope only.
    scope_nodes = _iter_scope_nodes(func_node.body)
    changed = True
    while changed:
        changed = False
        for node in scope_nodes:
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


def _analyze_block(
    stmts: list[ast.stmt],
    scope: _Scope,
    func_name: str | None,
    tainted: set[str],
    record: Callable[[str, str], None],
) -> None:
    """Analyze a single lexical block in statement order and recurse into nested scopes."""
    for stmt in stmts:
        _apply_scope_import(stmt, scope)
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            child_scope = scope.child_for_function(stmt)
            child_tainted = _collect_tainted_vars(stmt)
            _analyze_block(stmt.body, child_scope, stmt.name, child_tainted, record)
            continue
        if isinstance(stmt, ast.ClassDef):
            child_scope = scope.child_for_class()
            _analyze_block(stmt.body, child_scope, None, set(), record)
            continue

        # Process calls and nested statements inside compound control-flow nodes.
        _analyze_stmt_nodes(stmt, scope, func_name, tainted, record)


def _analyze_calls_in_expr(
    expr: ast.AST,
    scope: _Scope,
    func_name: str | None,
    tainted: set[str],
    record: Callable[[str, str], None],
) -> None:
    for sub in ast.walk(expr):
        if not isinstance(sub, ast.Call):
            continue
        chain_str = ".".join(_attr_chain(sub.func)) or "<expr>"
        is_net = _is_net_ssrf_call(sub, scope)
        is_exec = _is_exec_deser_call(sub, scope)
        is_sql = _is_sql_tmpl_call(sub, scope)
        is_path = _is_path_fs_call(sub, scope)
        lineno = getattr(sub, "lineno", 0)
        if is_net:
            record("net_ssrf_sink", f"L{lineno}:{chain_str}")
        if is_exec:
            record("exec_deser_sink", f"L{lineno}:{chain_str}")
        if is_sql:
            record("sql_tmpl_sink", f"L{lineno}:{chain_str}")
        if is_path:
            record("path_fs_sink", f"L{lineno}:{chain_str}")
        if func_name is not None and tainted and (is_net or is_exec or is_sql or is_path):
            arg_names: set[str] = set()
            for a in sub.args:
                arg_names |= _names_in_expr(a)
            for kw in sub.keywords:
                arg_names |= _names_in_expr(kw.value)
            hit = sorted(arg_names & tainted)
            if hit:
                record("taint_to_sink", f"{func_name}:L{lineno}:{','.join(hit)}")


def _analyze_stmt_nodes(
    stmt: ast.stmt,
    scope: _Scope,
    func_name: str | None,
    tainted: set[str],
    record: Callable[[str, str], None],
) -> None:
    if isinstance(stmt, ast.Assign):
        _analyze_calls_in_expr(stmt.value, scope, func_name, tainted, record)
        for tgt in stmt.targets:
            _apply_scope_binding(tgt, stmt.value, scope)
    elif isinstance(stmt, ast.AnnAssign):
        if stmt.value is not None:
            _analyze_calls_in_expr(stmt.value, scope, func_name, tainted, record)
            _apply_scope_binding(stmt.target, stmt.value, scope)
    elif isinstance(stmt, (ast.With, ast.AsyncWith)):
        for item in stmt.items:
            _analyze_calls_in_expr(item.context_expr, scope, func_name, tainted, record)
            if item.optional_vars is not None:
                _apply_scope_binding(item.optional_vars, item.context_expr, scope)
        _analyze_block(stmt.body, scope, func_name, tainted, record)
    elif isinstance(stmt, (ast.If, ast.While)):
        _analyze_calls_in_expr(stmt.test, scope, func_name, tainted, record)
        _analyze_block(stmt.body, scope, func_name, tainted, record)
        _analyze_block(stmt.orelse, scope, func_name, tainted, record)
    elif isinstance(stmt, (ast.For, ast.AsyncFor)):
        _analyze_calls_in_expr(stmt.iter, scope, func_name, tainted, record)
        _analyze_block(stmt.body, scope, func_name, tainted, record)
        _analyze_block(stmt.orelse, scope, func_name, tainted, record)
    elif isinstance(stmt, ast.Try):
        _analyze_block(stmt.body, scope, func_name, tainted, record)
        for handler in stmt.handlers:
            _analyze_block(handler.body, scope, func_name, tainted, record)
        _analyze_block(stmt.orelse, scope, func_name, tainted, record)
        _analyze_block(stmt.finalbody, scope, func_name, tainted, record)
    else:
        for child in ast.iter_child_nodes(stmt):
            if isinstance(child, ast.expr):
                _analyze_calls_in_expr(child, scope, func_name, tainted, record)
            elif isinstance(child, ast.stmt):
                _analyze_block([child], scope, func_name, tainted, record)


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

    cats: set[str] = set()
    evidence: dict[str, list[str]] = {}

    def _record(cat: str, detail: str) -> None:
        cats.add(cat)
        evidence.setdefault(cat, []).append(detail)

    if removed_guard_hint:
        _record("auth_guard_delta", "removed_guard_hint")

    root_scope = _Scope()
    _analyze_block(tree.body, root_scope, None, set(), _record)

    sorted_cats = sorted(cats)
    return {
        "parse_ok": True,
        "risk_categories": sorted_cats,
        "risk_tier": compute_risk_tier(sorted_cats),
        "guard_removed": bool(removed_guard_hint),
        "evidence": {k: sorted(set(v)) for k, v in sorted(evidence.items())},
    }
