#!/usr/bin/env python3
"""Total lossless .wenz S-expression codec and Wen-Core AST converter.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Zero runtime ``history/`` reads.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

AST_SCHEMA_VERSION = "wen-core-ast-v1"
WALL_TAGS = frozenset({"理", "验", "愿", "未", "述"})
VIS_TAGS = frozenset({"透", "藏", "立"})
SORT_HEADS = frozenset({"型", "界", "升", "大"})
LOGIC_HEADS = frozenset({"合", "合立", "分命", "或", "非", "有", "然真"})


class WenzCodecError(ValueError):
    """Raised when .wenz tokenization, parsing, or AST lowering fails."""

    def __init__(self, message: str, line: int | None = None, col: int | None = None) -> None:
        self.line = line
        self.col = col
        loc = f" (line {line}, col {col})" if line is not None and col is not None else ""
        super().__init__(f"{message}{loc}")


@dataclass(frozen=True)
class Token:
    kind: str  # LPAREN, RPAREN, LBRACK, RBRACK, STR, SYM
    value: str
    line: int
    col: int


def tokenize_wenz(text: str) -> tuple[list[Token], list[str]]:
    """Tokenize a .wenz source string without dropping any semantic token.

    Returns ``(tokens, comments)``. Line comments starting with ``;`` are
    captured in order in ``comments``. Bilingual symbols such as
    ``代理迹态|Ad1TraceState`` stay a single ``SYM`` token, while module header
    separators adjacent to quoted strings (e.g. ``ID|"zh"|"en"``) split cleanly
    into ``SYM(ID), SYM(|), STR(zh), SYM(|), STR(en)``.
    """
    tokens: list[Token] = []
    comments: list[str] = []
    i = 0
    n = len(text)
    line = 1
    col = 1

    while i < n:
        ch = text[i]
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == ";":
            start = i
            while i < n and text[i] != "\n":
                i += 1
            comments.append(text[start:i])
            continue
        if ch == "(":
            tokens.append(Token("LPAREN", "(", line, col))
            i += 1
            col += 1
            continue
        if ch == ")":
            tokens.append(Token("RPAREN", ")", line, col))
            i += 1
            col += 1
            continue
        if ch == "[":
            tokens.append(Token("LBRACK", "[", line, col))
            i += 1
            col += 1
            continue
        if ch == "]":
            tokens.append(Token("RBRACK", "]", line, col))
            i += 1
            col += 1
            continue
        if ch == '"':
            s_line, s_col = line, col
            i += 1
            col += 1
            buf: list[str] = []
            closed = False
            while i < n:
                c = text[i]
                if c == "\\":
                    if i + 1 >= n:
                        raise WenzCodecError("Unterminated escape sequence in string literal", line, col)
                    nxt = text[i + 1]
                    if nxt == "n":
                        buf.append("\n")
                    elif nxt == "t":
                        buf.append("\t")
                    elif nxt == "r":
                        buf.append("\r")
                    else:
                        buf.append(nxt)
                    i += 2
                    col += 2
                    continue
                if c == '"':
                    i += 1
                    col += 1
                    closed = True
                    break
                if c == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                buf.append(c)
                i += 1
            if not closed:
                raise WenzCodecError("Unterminated string literal", s_line, s_col)
            tokens.append(Token("STR", "".join(buf), s_line, s_col))
            continue

        # Symbol token: stop before whitespace, delimiters, comments, quotes.
        # Split trailing `|` when immediately followed by `"` so `ID|"zh"|"en"`
        # tokenizes canonically as ID, |, "zh", |, "en".
        s_line, s_col = line, col
        start = i
        while i < n and text[i] not in " \t\r\n()[];\"":
            if text[i] == "|" and i + 1 < n and text[i + 1] == '"':
                if i > start:
                    tokens.append(Token("SYM", text[start:i], s_line, s_col))
                tokens.append(Token("SYM", "|", line, col))
                i += 1
                col += 1
                start = i
                s_line, s_col = line, col
                break
            i += 1
            col += 1
        if i > start:
            tokens.append(Token("SYM", text[start:i], s_line, s_col))

    return tokens, comments


def escape_str(value: str) -> str:
    return (
        value.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def parse_sexprs(text: str) -> tuple[list[dict[str, Any]], list[str]]:
    """Parse .wenz text into a list of canonical S-expression dicts + comments."""
    tokens, comments = tokenize_wenz(text)
    pos = 0
    total = len(tokens)

    def read_one() -> dict[str, Any]:
        nonlocal pos
        if pos >= total:
            raise WenzCodecError("Unexpected end of input while parsing S-expression")
        tok = tokens[pos]
        pos += 1
        if tok.kind == "SYM":
            return {"t": "sym", "v": tok.value}
        if tok.kind == "STR":
            return {"t": "str", "v": tok.value}
        if tok.kind == "LPAREN":
            items: list[dict[str, Any]] = []
            while True:
                if pos >= total:
                    raise WenzCodecError("Unclosed '('", tok.line, tok.col)
                if tokens[pos].kind == "RPAREN":
                    pos += 1
                    return {"t": "list", "items": items}
                items.append(read_one())
        if tok.kind == "LBRACK":
            items = []
            while True:
                if pos >= total:
                    raise WenzCodecError("Unclosed '['", tok.line, tok.col)
                if tokens[pos].kind == "RBRACK":
                    pos += 1
                    return {"t": "bracket", "items": items}
                items.append(read_one())
        raise WenzCodecError(f"Unexpected closing delimiter '{tok.value}'", tok.line, tok.col)

    forms: list[dict[str, Any]] = []
    while pos < total:
        forms.append(read_one())
    return forms, comments


def format_sexpr(node: dict[str, Any]) -> str:
    """Format a canonical S-expression dict back into valid .wenz syntax."""
    t = node["t"]
    if t == "sym":
        return node["v"]
    if t == "str":
        return f'"{escape_str(node["v"])}"'
    if t == "list":
        return "(" + " ".join(format_sexpr(x) for x in node["items"]) + ")"
    if t == "bracket":
        return "[" + " ".join(format_sexpr(x) for x in node["items"]) + "]"
    raise WenzCodecError(f"Unknown S-expression node tag: {t!r}")


def sexpr_equal(wenz_a: str, wenz_b: str) -> bool:
    """Return True iff two .wenz texts parse to identical S-expression trees."""
    forms_a, _ = parse_sexprs(wenz_a)
    forms_b, _ = parse_sexprs(wenz_b)
    return forms_a == forms_b


def _is_sym(node: dict[str, Any], value: str | None = None) -> bool:
    if node.get("t") != "sym":
        return False
    return value is None or node.get("v") == value


def _is_str(node: dict[str, Any]) -> bool:
    return node.get("t") == "str"


def _is_list(node: dict[str, Any]) -> bool:
    return node.get("t") == "list"


def _is_bracket(node: dict[str, Any]) -> bool:
    return node.get("t") == "bracket"


def _parse_params_sexpr(node: dict[str, Any]) -> list[dict[str, Any]] | None:
    if not _is_list(node):
        return None
    params: list[dict[str, Any]] = []
    for item in node["items"]:
        if not _is_bracket(item):
            return None
        its = item["items"]
        if len(its) != 3 or not _is_sym(its[0]) or not _is_sym(its[1], ":"):
            return None
        params.append({"name": its[0]["v"], "type": sexpr_to_expr(its[2])})
    return params


def _parse_match_arm(node: dict[str, Any]) -> dict[str, Any] | None:
    if not _is_bracket(node):
        return None
    its = node["items"]
    if len(its) != 4:
        return None
    ctor, binders_node, arrow_tok, body_node = its
    if not _is_sym(ctor) or not _is_list(binders_node) or not _is_sym(arrow_tok, "=>"):
        return None
    binders: list[str] = []
    for b in binders_node["items"]:
        if not _is_sym(b):
            return None
        binders.append(b["v"])
    return {"ctor": ctor["v"], "binders": binders, "body": sexpr_to_expr(body_node)}


def sexpr_to_expr(node: dict[str, Any]) -> dict[str, Any]:
    """Convert a canonical S-expression into a typed Wen-Core AST Expr."""
    t = node["t"]
    if t == "sym":
        return {"kind": "sym", "name": node["v"]}
    if t == "str":
        return {"kind": "str", "value": node["v"]}
    if t == "list":
        its = node["items"]
        if not its:
            return {"kind": "raw_expr", "sexpr": node}
        head = its[0]
        if _is_sym(head):
            hv = head["v"]
            if hv == "@" and len(its) >= 2 and all(_is_sym(x) for x in its[1:]):
                return {"kind": "univ_app", "head": its[1]["v"], "levels": [x["v"] for x in its[2:]]}
            if hv == "函" and len(its) == 3:
                params = _parse_params_sexpr(its[1])
                if params is not None:
                    return {"kind": "lam", "params": params, "body": sexpr_to_expr(its[2])}
            if hv == "全" and len(its) == 3:
                params = _parse_params_sexpr(its[1])
                if params is not None:
                    return {"kind": "forall", "params": params, "body": sexpr_to_expr(its[2])}
            if hv == "箭" and len(its) >= 3:
                return {"kind": "arrow", "args": [sexpr_to_expr(x) for x in its[1:]]}
            if hv == "析" and len(its) >= 5 and _is_sym(its[2], ":"):
                arms: list[dict[str, Any]] = []
                all_ok = True
                for arm_node in its[4:]:
                    arm = _parse_match_arm(arm_node)
                    if arm is None:
                        all_ok = False
                        break
                    arms.append(arm)
                if all_ok:
                    return {
                        "kind": "match",
                        "scrut": sexpr_to_expr(its[1]),
                        "motive": sexpr_to_expr(its[3]),
                        "arms": arms,
                    }
            if hv in SORT_HEADS and ((hv == "大" and len(its) == 3) or (hv != "大" and len(its) == 2)):
                return {"kind": "sort", "sort": hv, "args": [sexpr_to_expr(x) for x in its[1:]]}
            if hv in LOGIC_HEADS and len(its) >= 2:
                return {"kind": "logic", "op": hv, "args": [sexpr_to_expr(x) for x in its[1:]]}
            # Preserve exact head/args without conflating special syntax heads that didn't match arity
            if hv not in {"@", "函", "全", "箭", "析"}:
                return {"kind": "app", "fn": {"kind": "sym", "name": hv}, "args": [sexpr_to_expr(x) for x in its[1:]]}
            return {"kind": "raw_expr", "sexpr": node}
        if len(its) >= 1 and all(x["t"] in {"sym", "str", "list"} for x in its):
            return {"kind": "app", "fn": sexpr_to_expr(its[0]), "args": [sexpr_to_expr(x) for x in its[1:]]}
        return {"kind": "raw_expr", "sexpr": node}
    return {"kind": "raw_expr", "sexpr": node}


def expr_to_sexpr(expr: dict[str, Any]) -> dict[str, Any]:
    """Lower a Wen-Core AST Expr back into its canonical S-expression dict."""
    k = expr["kind"]
    if k == "sym":
        return {"t": "sym", "v": expr["name"]}
    if k == "str":
        return {"t": "str", "v": expr["value"]}
    if k == "univ_app":
        items = [{"t": "sym", "v": "@"}, {"t": "sym", "v": expr["head"]}]
        items.extend({"t": "sym", "v": lv} for lv in expr["levels"])
        return {"t": "list", "items": items}
    if k == "lam":
        return {"t": "list", "items": [{"t": "sym", "v": "函"}, _params_to_sexpr(expr["params"]), expr_to_sexpr(expr["body"])]}
    if k == "forall":
        return {"t": "list", "items": [{"t": "sym", "v": "全"}, _params_to_sexpr(expr["params"]), expr_to_sexpr(expr["body"])]}
    if k == "arrow":
        return {"t": "list", "items": [{"t": "sym", "v": "箭"}, *[expr_to_sexpr(a) for a in expr["args"]]]}
    if k == "match":
        items = [
            {"t": "sym", "v": "析"},
            expr_to_sexpr(expr["scrut"]),
            {"t": "sym", "v": ":"},
            expr_to_sexpr(expr["motive"]),
        ]
        for arm in expr["arms"]:
            items.append({
                "t": "bracket",
                "items": [
                    {"t": "sym", "v": arm["ctor"]},
                    {"t": "list", "items": [{"t": "sym", "v": b} for b in arm["binders"]]},
                    {"t": "sym", "v": "=>"},
                    expr_to_sexpr(arm["body"]),
                ],
            })
        return {"t": "list", "items": items}
    if k == "sort":
        return {"t": "list", "items": [{"t": "sym", "v": expr["sort"]}, *[expr_to_sexpr(a) for a in expr["args"]]]}
    if k == "logic":
        return {"t": "list", "items": [{"t": "sym", "v": expr["op"]}, *[expr_to_sexpr(a) for a in expr["args"]]]}
    if k == "app":
        return {"t": "list", "items": [expr_to_sexpr(expr["fn"]), *[expr_to_sexpr(a) for a in expr["args"]]]}
    if k == "raw_expr":
        return expr["sexpr"]
    raise WenzCodecError(f"Unknown Expr kind: {k!r}")


def _params_to_sexpr(params: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        "t": "list",
        "items": [
            {
                "t": "bracket",
                "items": [
                    {"t": "sym", "v": p["name"]},
                    {"t": "sym", "v": ":"},
                    expr_to_sexpr(p["type"]),
                ],
            }
            for p in params
        ],
    }


def _parse_univ_params(node: dict[str, Any]) -> list[str] | None:
    if not _is_bracket(node):
        return None
    if not all(_is_sym(x) for x in node["items"]):
        return None
    return [x["v"] for x in node["items"]]


def _parse_ctor(node: dict[str, Any]) -> dict[str, Any] | None:
    if not _is_list(node):
        return None
    its = node["items"]
    if len(its) != 5 or not _is_sym(its[0], "构") or not _is_sym(its[1]) or not _is_sym(its[3], ":"):
        return None
    params = _parse_params_sexpr(its[2])
    if params is None:
        return None
    return {"name": its[1]["v"], "params": params, "result_type": sexpr_to_expr(its[4])}


def _parse_decl(node: dict[str, Any]) -> dict[str, Any]:
    if not _is_list(node) or not node["items"]:
        return {"kind": "raw_decl", "sexpr": node}
    its = node["items"]

    # Standalone (立 ...) axiom declaration fallback
    if _is_sym(its[0], "立") and len(its) >= 6:
        idx = 1
        if not _is_sym(its[idx]):
            return {"kind": "raw_decl", "sexpr": node}
        name = its[idx]["v"]
        idx += 1
        univ_params: list[str] = []
        if idx < len(its) and _is_bracket(its[idx]):
            up = _parse_univ_params(its[idx])
            if up is None:
                return {"kind": "raw_decl", "sexpr": node}
            univ_params = up
            idx += 1
        if idx + 3 < len(its) and _is_list(its[idx]) and len(its[idx]["items"]) == 1 and _is_sym(its[idx]["items"][0]):
            wall = its[idx]["items"][0]["v"]
            params = _parse_params_sexpr(its[idx + 1])
            if wall in WALL_TAGS and params is not None and _is_sym(its[idx + 2], ":") and idx + 4 == len(its):
                return {
                    "kind": "axiom",
                    "vis": "立",
                    "name": name,
                    "univ_params": univ_params,
                    "wall": wall,
                    "params": params,
                    "result_type": sexpr_to_expr(its[idx + 3]),
                }
        return {"kind": "raw_decl", "sexpr": node}

    if not _is_sym(its[0], "出") or len(its) < 8:
        return {"kind": "raw_decl", "sexpr": node}
    if not _is_sym(its[1]) or not _is_sym(its[2]):
        return {"kind": "raw_decl", "sexpr": node}
    dkind = its[1]["v"]
    vis = its[2]["v"]
    if vis not in VIS_TAGS:
        return {"kind": "raw_decl", "sexpr": node}

    if dkind == "体":
        if not _is_sym(its[3]) or not _is_sym(its[4]):
            return {"kind": "raw_decl", "sexpr": node}
        name = its[3]["v"]
        rec_name = its[4]["v"]
        idx = 5
        univ_params = []
        if idx < len(its) and _is_bracket(its[idx]):
            up = _parse_univ_params(its[idx])
            if up is None:
                return {"kind": "raw_decl", "sexpr": node}
            univ_params = up
            idx += 1
        if idx + 4 > len(its):
            return {"kind": "raw_decl", "sexpr": node}
        wall_node = its[idx]
        if not (_is_list(wall_node) and len(wall_node["items"]) == 1 and _is_sym(wall_node["items"][0])):
            return {"kind": "raw_decl", "sexpr": node}
        wall = wall_node["items"][0]["v"]
        if wall not in WALL_TAGS:
            return {"kind": "raw_decl", "sexpr": node}
        params = _parse_params_sexpr(its[idx + 1])
        if params is None or not _is_sym(its[idx + 2], ":"):
            return {"kind": "raw_decl", "sexpr": node}
        result_type = sexpr_to_expr(its[idx + 3])
        ctors: list[dict[str, Any]] = []
        for cn in its[idx + 4:]:
            c = _parse_ctor(cn)
            if c is None:
                return {"kind": "raw_decl", "sexpr": node}
            ctors.append(c)
        return {
            "kind": "inductive",
            "vis": vis,
            "name": name,
            "rec_name": rec_name,
            "univ_params": univ_params,
            "wall": wall,
            "params": params,
            "result_type": result_type,
            "ctors": ctors,
        }

    if dkind in {"用", "律"}:
        if not _is_sym(its[3]):
            return {"kind": "raw_decl", "sexpr": node}
        name = its[3]["v"]
        idx = 4
        univ_params = []
        if idx < len(its) and _is_bracket(its[idx]):
            up = _parse_univ_params(its[idx])
            if up is None:
                return {"kind": "raw_decl", "sexpr": node}
            univ_params = up
            idx += 1
        if idx + 4 > len(its):
            return {"kind": "raw_decl", "sexpr": node}
        wall_node = its[idx]
        if not (_is_list(wall_node) and len(wall_node["items"]) == 1 and _is_sym(wall_node["items"][0])):
            return {"kind": "raw_decl", "sexpr": node}
        wall = wall_node["items"][0]["v"]
        if wall not in WALL_TAGS:
            return {"kind": "raw_decl", "sexpr": node}
        params = _parse_params_sexpr(its[idx + 1])
        if params is None or not _is_sym(its[idx + 2], ":"):
            return {"kind": "raw_decl", "sexpr": node}
        result_type = sexpr_to_expr(its[idx + 3])
        tail = its[idx + 4:]
        if not tail:
            if dkind == "用":
                return {
                    "kind": "fn",
                    "vis": vis,
                    "name": name,
                    "univ_params": univ_params,
                    "wall": wall,
                    "params": params,
                    "result_type": result_type,
                    "body": None,
                }
            return {"kind": "raw_decl", "sexpr": node}
        if len(tail) == 2 and _is_sym(tail[0], ":="):
            return {
                "kind": "fn" if dkind == "用" else "law",
                "vis": vis,
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "body": sexpr_to_expr(tail[1]),
            }
        return {"kind": "raw_decl", "sexpr": node}

    return {"kind": "raw_decl", "sexpr": node}


def _decl_to_sexpr(decl: dict[str, Any]) -> dict[str, Any]:
    k = decl["kind"]
    if k == "raw_decl":
        return decl["sexpr"]
    if k == "axiom":
        items: list[dict[str, Any]] = [{"t": "sym", "v": "立"}, {"t": "sym", "v": decl["name"]}]
        if decl["univ_params"]:
            items.append({"t": "bracket", "items": [{"t": "sym", "v": u} for u in decl["univ_params"]]})
        items.extend([
            {"t": "list", "items": [{"t": "sym", "v": decl["wall"]}]},
            _params_to_sexpr(decl["params"]),
            {"t": "sym", "v": ":"},
            expr_to_sexpr(decl["result_type"]),
        ])
        return {"t": "list", "items": items}
    if k == "inductive":
        items = [
            {"t": "sym", "v": "出"},
            {"t": "sym", "v": "体"},
            {"t": "sym", "v": decl["vis"]},
            {"t": "sym", "v": decl["name"]},
            {"t": "sym", "v": decl["rec_name"]},
        ]
        if decl["univ_params"]:
            items.append({"t": "bracket", "items": [{"t": "sym", "v": u} for u in decl["univ_params"]]})
        items.extend([
            {"t": "list", "items": [{"t": "sym", "v": decl["wall"]}]},
            _params_to_sexpr(decl["params"]),
            {"t": "sym", "v": ":"},
            expr_to_sexpr(decl["result_type"]),
        ])
        for c in decl["ctors"]:
            items.append({
                "t": "list",
                "items": [
                    {"t": "sym", "v": "构"},
                    {"t": "sym", "v": c["name"]},
                    _params_to_sexpr(c["params"]),
                    {"t": "sym", "v": ":"},
                    expr_to_sexpr(c["result_type"]),
                ],
            })
        return {"t": "list", "items": items}
    if k in {"fn", "law"}:
        head = "用" if k == "fn" else "律"
        items = [
            {"t": "sym", "v": "出"},
            {"t": "sym", "v": head},
            {"t": "sym", "v": decl["vis"]},
            {"t": "sym", "v": decl["name"]},
        ]
        if decl["univ_params"]:
            items.append({"t": "bracket", "items": [{"t": "sym", "v": u} for u in decl["univ_params"]]})
        items.extend([
            {"t": "list", "items": [{"t": "sym", "v": decl["wall"]}]},
            _params_to_sexpr(decl["params"]),
            {"t": "sym", "v": ":"},
            expr_to_sexpr(decl["result_type"]),
        ])
        if decl.get("body") is not None:
            items.append({"t": "sym", "v": ":="})
            items.append(expr_to_sexpr(decl["body"]))
        return {"t": "list", "items": items}
    raise WenzCodecError(f"Unknown Decl kind: {k!r}")


def wenz_to_ast(text: str) -> dict[str, Any]:
    """Parse real .wenz source text into a lossless Wen-Core AST Program."""
    forms, comments = parse_sexprs(text)
    modules: list[dict[str, Any]] = []
    for form in forms:
        if not _is_list(form) or len(form["items"]) < 6:
            raise WenzCodecError(f"Top-level .wenz form must be a (子 ...) unit: {format_sexpr(form)[:80]}")
        its = form["items"]
        if (
            not _is_sym(its[0], "子")
            or not _is_sym(its[1])
            or not _is_sym(its[2], "|")
            or not _is_str(its[3])
            or not _is_sym(its[4], "|")
            or not _is_str(its[5])
        ):
            raise WenzCodecError(f"Malformed (子 ...) header: {format_sexpr(form)[:80]}")
        decls = [_parse_decl(d) for d in its[6:]]
        modules.append({
            "kind": "module",
            "unit_id": its[1]["v"],
            "zh_label": its[3]["v"],
            "en_label": its[5]["v"],
            "decls": decls,
        })
    return {
        "kind": "program",
        "schema_version": AST_SCHEMA_VERSION,
        "modules": modules,
        "comments": comments,
    }


def _format_params_wenz(params: list[dict[str, Any]]) -> str:
    if not params:
        return "()"
    inner = " ".join(f"[{p['name']} : {format_sexpr(expr_to_sexpr(p['type']))}]" for p in params)
    return f"({inner})"


def _format_decl_wenz(decl: dict[str, Any]) -> str:
    k = decl["kind"]
    if k == "raw_decl":
        return format_sexpr(decl["sexpr"])
    if k == "axiom":
        up = f" [{' '.join(decl['univ_params'])}]" if decl["univ_params"] else ""
        return (
            f"(立 {decl['name']}{up} ({decl['wall']}) "
            f"{_format_params_wenz(decl['params'])} : {format_sexpr(expr_to_sexpr(decl['result_type']))})"
        )
    if k == "inductive":
        up = f" [{' '.join(decl['univ_params'])}]" if decl["univ_params"] else ""
        head = (
            f"(出 体 {decl['vis']} {decl['name']} {decl['rec_name']}{up} ({decl['wall']}) "
            f"{_format_params_wenz(decl['params'])} : {format_sexpr(expr_to_sexpr(decl['result_type']))}"
        )
        if not decl["ctors"]:
            return head + ")"
        ctors = [
            f"  (构 {c['name']} {_format_params_wenz(c['params'])} : {format_sexpr(expr_to_sexpr(c['result_type']))})"
            for c in decl["ctors"]
        ]
        return head + "\n" + "\n".join(ctors) + ")"
    if k in {"fn", "law"}:
        head_kw = "用" if k == "fn" else "律"
        up = f" [{' '.join(decl['univ_params'])}]" if decl["univ_params"] else ""
        sig = (
            f"(出 {head_kw} {decl['vis']} {decl['name']}{up} ({decl['wall']}) "
            f"{_format_params_wenz(decl['params'])} : {format_sexpr(expr_to_sexpr(decl['result_type']))}"
        )
        if decl.get("body") is None:
            return sig + ")"
        return sig + " :=\n  " + format_sexpr(expr_to_sexpr(decl["body"])) + ")"
    raise WenzCodecError(f"Unknown Decl kind: {k!r}")


def ast_to_wenz(ast: dict[str, Any], include_comments: bool = True) -> str:
    """Lower a Wen-Core AST Program back into canonical, readable .wenz text."""
    if ast.get("kind") != "program":
        raise WenzCodecError(f"Expected Program AST, got kind={ast.get('kind')!r}")
    parts: list[str] = []
    if include_comments and ast.get("comments"):
        parts.extend(ast["comments"])
        parts.append("")
    for mod in ast["modules"]:
        header = f'(子 {mod["unit_id"]}|"{escape_str(mod["zh_label"])}"|"{escape_str(mod["en_label"])}"'
        body = "\n".join(_format_decl_wenz(d) for d in mod["decls"])
        parts.append(f"{header}\n{body}\n)" if body else f"{header})")
        parts.append("")
    return "\n".join(parts).rstrip() + "\n"
