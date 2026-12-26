"""Thin Phi v4 (Hardened Lean Extractor + Strict Slot Binding + Fail-Closed Gates).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
from typing import Any

from d_ledger import (
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    LedgerTargetSpec,
    ReceiptRecord,
    evaluate_d_ledger,
    is_nonempty_str,
    is_strict_int,
)


VALID_TAGS = frozenset({"验", "愿", "闻"})
TAINT_S2, TAINT_S3, TAINT_U, TAINT_EFF = 1, 2, 4, 8
ALLOWED_EXPR_KINDS = frozenset({
    "App", "Arrow", "And", "Not", "Eq", "Le", "StructProj", "Var", "Const",
})
FORBIDDEN_AST_KINDS = frozenset({
    "HigherOrderCallback", "UnknownPred", "TypeclassBlackbox", "RecursiveUnexpanded",
})
ALLOWED_OBLIGS_TOP = frozenset({"ForallTelescope", "FiniteStruct"})
FORBIDDEN_LEAN_TOKENS = FORBIDDEN_AST_KINDS | frozenset({
    "sorry", "sorryAx", "admit", "axiom", "unsafe", "partial", "opaque",
    "MetaM", "TacticM", "CoreM", "TermElabM", "CommandElabM",
    "native_decide", "implemented_by", "extern", "macro", "elab", "syntax",
})
LEAN_IDENT_RE = re.compile(r"[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*")
LEAN_DECL_STOP_KW = frozenset({
    "theorem", "def", "structure", "abbrev", "inductive", "lemma",
    "private", "protected", "noncomputable", "partial", "unsafe",
    "axiom", "opaque", "instance", "class", "variable", "open",
    "section", "end", "namespace", "example", "mutual",
    "set_option", "universe", "attribute",
})
LEAN_HEADER_MOD_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|def|structure|abbrev|inductive|lemma)\s+"
    r"([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*(?:\.[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*)*)"
    r"(?:\.\{[^}]*\})?(?=\s|$|:|\(|\{|\[)"
)
LEAN_NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
LEAN_SEC_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?")
LEAN_END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?(?:\s|$)")


@dataclass(frozen=True)
class LeanDeclInfo:
    file_path: str
    symbol_name: str
    symbol_kind: str
    ok: bool
    binders: tuple[str, ...]
    type_tokens: frozenset[str]
    body_tokens: frozenset[str]
    forbidden_hits: tuple[str, ...]
    binder_type_tokens: tuple[tuple[str, frozenset[str]], ...] = ()
    error: str = ""


def _strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch, nxt = src[i], src[i : i + 2]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if src[i + 1] == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                out.append('"')
                in_str = False
            else:
                out.append("\n" if ch == "\n" else " ")
        elif depth > 0:
            if nxt in ("/-", "-/"):
                depth += 1 if nxt == "/-" else -1
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
        elif nxt == "/-":
            depth, i = 1, i + 2
            out.extend((" ", " "))
            continue
        elif nxt == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        else:
            in_str = ch == '"'
            out.append(ch)
        i += 1
    return "".join(out)


def _is_decl_stop_line(stripped: str) -> bool:
    if stripped.startswith(("#", "@[")):
        return True
    m = LEAN_IDENT_RE.match(stripped)
    return bool(m and m.group(0) in LEAN_DECL_STOP_KW)


def _pop_scope(stack: list[tuple[str, tuple[str, ...]]], end_name: str | None) -> None:
    if not stack:
        return
    if not end_name:
        stack.pop()
        return
    parts = tuple(end_name.split("."))
    for idx in range(len(stack) - 1, -1, -1):
        kind, sparts = stack[idx]
        if sparts == parts or (kind == "namespace" and sparts[-len(parts) :] == parts):
            del stack[idx:]
            return


def _match_symbol(ns_stack: list[tuple[str, tuple[str, ...]]], dname: str, sym: str) -> bool:
    if "." not in sym:
        return dname == sym
    active_ns: list[str] = []
    for kind, parts in ns_stack:
        if kind == "namespace":
            active_ns.extend(parts)
    fq = ".".join(active_ns + [dname])
    return fq == sym or fq.endswith(f".{sym}")


def _find_lean_decl_slice(clean_src: str, symbol_name: str, symbol_kind: str) -> str | None:
    lines = clean_src.splitlines(keepends=True)
    scope_stack: list[tuple[str, tuple[str, ...]]] = []
    matches: list[str] = []
    i, n_lines = 0, len(lines)
    while i < n_lines:
        raw_ln = lines[i]
        stripped = raw_ln.strip()
        indent = len(raw_ln) - len(raw_ln.lstrip(" \t"))
        ns_m = LEAN_NS_RE.match(stripped)
        if ns_m:
            scope_stack.append(("namespace", tuple(ns_m.group(1).split("."))))
            i += 1
            continue
        sec_m = LEAN_SEC_RE.match(stripped)
        if sec_m:
            nm = sec_m.group(1)
            scope_stack.append(("section", tuple(nm.split(".")) if nm else ()))
            i += 1
            continue
        end_m = LEAN_END_RE.match(stripped)
        if end_m:
            _pop_scope(scope_stack, end_m.group(1))
            i += 1
            continue
        hm = LEAN_HEADER_MOD_RE.match(stripped)
        if (
            hm
            and hm.group(1) == symbol_kind
            and _match_symbol(scope_stack, hm.group(2), symbol_name)
        ):
            j = i + 1
            while j < n_lines:
                nxt_raw = lines[j]
                nxt_str = nxt_raw.strip()
                if nxt_str:
                    nxt_ind = len(nxt_raw) - len(nxt_raw.lstrip(" \t"))
                    if nxt_ind <= indent and _is_decl_stop_line(nxt_str):
                        break
                j += 1
            matches.append("".join(lines[i:j]))
            i = j
            continue
        i += 1
    if len(matches) != 1:
        return None
    return matches[0]


def _split_top_colon(text: str) -> tuple[str, str] | None:
    depth = 0
    for i, ch in enumerate(text):
        if ch in "({[⟨":
            depth += 1
        elif ch in ")}]⟩":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and text[i : i + 2] != ":=":
            return (text[:i], text[i + 1 :])
    return None


def _has_nested_domain_arrow(type_str: str) -> bool:
    depth = 0
    nested_arrow = False
    top_arrow = False
    i, n = 0, len(type_str)
    while i < n:
        ch = type_str[i]
        if ch in "({[⟨":
            depth += 1
        elif ch in ")}]⟩":
            depth = max(0, depth - 1)
        elif ch == "→" or type_str[i : i + 2] == "->":
            if depth > 0:
                nested_arrow = True
            else:
                top_arrow = True
            if ch == "-":
                i += 1
        i += 1
    return nested_arrow and top_arrow


def _is_higher_order_binder_type(type_str: str) -> bool:
    if _has_nested_domain_arrow(type_str):
        return True
    s = type_str.strip()
    if s.startswith(("∀", "Π")):
        return False
    has_top_arrow = "→" in s or "->" in s
    if not has_top_arrow:
        return False
    toks = LEAN_IDENT_RE.findall(s)
    return not toks or toks[-1] not in ("Prop", "Bool")


def _parse_structure_decl(
    decl_slice: str,
) -> tuple[bool, tuple[str, ...], frozenset[str], frozenset[str], tuple[str, ...]]:
    where_m = re.search(r"\bwhere\b|::", decl_slice)
    if where_m is None:
        return (False, (), frozenset(), frozenset(), ())
    fields_out: list[str] = []
    type_toks: set[str] = set()
    hits: list[str] = []
    base_indent: int | None = None
    for raw_ln in decl_slice[where_m.end() :].splitlines():
        stripped = raw_ln.strip()
        if not stripped:
            continue
        if stripped.startswith("deriving "):
            break
        indent = len(raw_ln) - len(raw_ln.lstrip(" \t"))
        if base_indent is None:
            base_indent = indent
        if indent == base_indent and ":" in stripped:
            lhs, rhs = stripped.split(":", 1)
            f_names = LEAN_IDENT_RE.findall(lhs)
            if f_names:
                if _has_nested_domain_arrow(rhs):
                    hits.append("HigherOrderCallback")
                fields_out.extend(f_names)
                type_toks.update(LEAN_IDENT_RE.findall(rhs))
                continue
        type_toks.update(LEAN_IDENT_RE.findall(stripped))
    ftoks = frozenset(type_toks)
    return (bool(fields_out), tuple(fields_out), ftoks, ftoks, tuple(hits))


def _extract_proof_branch(body_text: str, branch_index: int) -> str | None:
    s = body_text.strip()
    if branch_index < 1 or not (s.startswith("⟨") and s.endswith("⟩")):
        return None
    inner = s[1:-1]
    parts: list[str] = []
    depth, start = 0, 0
    for i, ch in enumerate(inner):
        if ch in "({[⟨":
            depth += 1
        elif ch in ")}]⟩":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(inner[start:i].strip())
            start = i + 1
    parts.append(inner[start:].strip())
    if branch_index > len(parts):
        return None
    return parts[branch_index - 1]


def _collect_free_body_tokens(body_text: str) -> frozenset[str]:
    free_toks: set[str] = set()
    lines = body_text.splitlines()
    tactic_shadows: list[tuple[int, str]] = []
    for raw_ln in lines:
        stripped = raw_ln.strip()
        if not stripped:
            continue
        indent = len(raw_ln) - len(raw_ln.lstrip(" \t"))
        tactic_shadows = [(ind, nm) for ind, nm in tactic_shadows if ind <= indent]
        shadow_set = {nm for _, nm in tactic_shadows}
        segs = [seg.strip() for seg in stripped.split(";")]
        for seg in segs:
            if not seg:
                continue
            local_line_shadow: set[str] = set(shadow_set)
            fun_m = re.match(r"^(?:fun|λ)\s+([^=]+?)\s*=>\s*(.*)$", seg)
            let_m = re.match(
                r"^(?:let|have)\s+([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*)\b([^:]*)(?::=(.*))?$",
                seg,
            )
            intro_m = re.match(r"^(?:intro|rintro)\s+(.+)$", seg)
            if fun_m:
                pat, expr = fun_m.group(1), fun_m.group(2)
                for btok in LEAN_IDENT_RE.findall(pat):
                    local_line_shadow.add(btok)
                for tok in LEAN_IDENT_RE.findall(expr):
                    if tok not in local_line_shadow:
                        free_toks.add(tok)
            elif let_m:
                bname = let_m.group(1)
                rhs = let_m.group(3) or ""
                for tok in LEAN_IDENT_RE.findall(rhs):
                    if tok not in local_line_shadow:
                        free_toks.add(tok)
                tactic_shadows.append((indent, bname))
                shadow_set.add(bname)
            elif intro_m:
                for btok in LEAN_IDENT_RE.findall(intro_m.group(1)):
                    tactic_shadows.append((indent, btok))
                    shadow_set.add(btok)
            else:
                for tok in LEAN_IDENT_RE.findall(seg):
                    if tok not in local_line_shadow:
                        free_toks.add(tok)
    return frozenset(free_toks)


def _parse_binder_decl(
    decl_slice: str,
    symbol_name: str,
    symbol_kind: str,
    branch_index: int | None = None,
) -> tuple[
    bool,
    tuple[str, ...],
    frozenset[str],
    frozenset[str],
    tuple[tuple[str, frozenset[str]], ...],
    tuple[str, ...],
]:
    short_name = symbol_name.rsplit(".", 1)[-1]
    hdr_m = re.search(rf"\b{re.escape(short_name)}(?:\.\{{[^}}]*\}})?", decl_slice)
    if hdr_m is None:
        return (False, (), frozenset(), frozenset(), (), ())
    rest = decl_slice[hdr_m.end() :]
    groups: list[tuple[str, str]] = []
    depth, grp_start, grp_open = 0, -1, ""
    in_ret, ret_start, ret_end, body_start = False, -1, -1, -1
    for i, ch in enumerate(rest):
        if ch in "({[⟨":
            if depth == 0 and not in_ret and ch in "({[":
                grp_start, grp_open = i, ch
            depth += 1
        elif ch in ")}]⟩":
            depth = max(0, depth - 1)
            if depth == 0 and not in_ret and grp_start >= 0:
                groups.append((grp_open, rest[grp_start + 1 : i]))
                grp_start = -1
        elif depth == 0:
            if rest[i : i + 2] == ":=":
                ret_end, body_start = (i if in_ret else -1), i + 2
                break
            if ch == ":" and not in_ret:
                in_ret, ret_start = True, i + 1
            elif in_ret and ch == "\n" and rest[i + 1 :].lstrip(" \t").startswith("|"):
                ret_end, body_start = i, i + 1
                break
    if body_start < 0:
        return (False, (), frozenset(), frozenset(), (), ())
    binders: list[str] = []
    type_toks: set[str] = set()
    btype_map: list[tuple[str, frozenset[str]]] = []
    hits: list[str] = []
    for g_open, grp_txt in groups:
        if g_open == "[":
            hits.append("TypeclassBlackbox")
            continue
        parts = _split_top_colon(grp_txt)
        if parts is not None:
            if _is_higher_order_binder_type(parts[1]):
                hits.append("HigherOrderCallback")
            b_names = LEAN_IDENT_RE.findall(parts[0])
            rhs_toks = frozenset(LEAN_IDENT_RE.findall(parts[1]))
            binders.extend(b_names)
            type_toks.update(rhs_toks)
            for bn in b_names:
                btype_map.append((bn, rhs_toks))
        elif g_open in "({":
            for bn in LEAN_IDENT_RE.findall(grp_txt):
                binders.append(bn)
                btype_map.append((bn, frozenset()))
        else:
            type_toks.update(LEAN_IDENT_RE.findall(grp_txt))
    if in_ret and ret_start >= 0 and ret_end >= ret_start:
        type_toks.update(LEAN_IDENT_RE.findall(rest[ret_start:ret_end]))
    raw_body = rest[body_start:]
    if branch_index is not None:
        branch_txt = _extract_proof_branch(raw_body, branch_index)
        if branch_txt is None:
            return (False, (), frozenset(), frozenset(), (), ())
        raw_body = branch_txt
    body_toks = _collect_free_body_tokens(raw_body)
    if symbol_kind == "def" and short_name in body_toks:
        hits.append("RecursiveUnexpanded")
    return (True, tuple(binders), frozenset(type_toks), body_toks, tuple(btype_map), tuple(hits))


def _fail_decl(
    fp: str, sn: str, sk: str, err: str, hits: tuple[str, ...] = (),
) -> LeanDeclInfo:
    return LeanDeclInfo(fp, sn, sk, False, (), frozenset(), frozenset(), hits, (), err)


def extract_lean_decl(
    repo_root: Path,
    file_path: str,
    symbol_name: str,
    symbol_kind: str,
    branch_index: int | None = None,
) -> LeanDeclInfo:
    target = repo_root / file_path
    if not target.is_file():
        return _fail_decl(file_path, symbol_name, symbol_kind, f"missing_lean_file:{file_path}")
    clean = _strip_lean_comments(target.read_text(encoding="utf-8"))
    decl_slice = _find_lean_decl_slice(clean, symbol_name, symbol_kind)
    if decl_slice is None:
        return _fail_decl(file_path, symbol_name, symbol_kind, f"missing_decl:{symbol_name}")
    toks = frozenset(LEAN_IDENT_RE.findall(decl_slice))
    bad_toks = list(sorted(toks & FORBIDDEN_LEAN_TOKENS))
    if symbol_kind == "structure":
        ok, binders, type_toks, body_toks, ast_hits = _parse_structure_decl(decl_slice)
        btype_map: tuple[tuple[str, frozenset[str]], ...] = ()
    else:
        ok, binders, type_toks, body_toks, btype_map, ast_hits = _parse_binder_decl(
            decl_slice, symbol_name, symbol_kind, branch_index=branch_index,
        )
    all_hits = tuple(dict.fromkeys(bad_toks + list(ast_hits)))
    if all_hits:
        err = f"forbidden:{','.join(all_hits)}"
        return _fail_decl(file_path, symbol_name, symbol_kind, err, all_hits)
    if not ok:
        return _fail_decl(file_path, symbol_name, symbol_kind, f"unparseable_decl:{symbol_name}")
    return LeanDeclInfo(
        file_path, symbol_name, symbol_kind, True,
        binders, type_toks, body_toks, (), btype_map,
    )


def _expand_lean_refs(lean_refs: tuple[Any, ...]) -> list[tuple[str, str, str, int | None]]:
    out: list[tuple[str, str, str, int | None]] = []
    for ref in lean_refs:
        if isinstance(ref, str):
            fp, sn, sk_raw = ref.split(":", 2)
            sk, _, br_s = sk_raw.partition("#")
            br = int(br_s) if br_s.isdigit() else None
            out.append((fp, sn, sk, br))
        elif isinstance(ref, tuple) and len(ref) == 3 and ":" not in ref[1]:
            out.append((ref[0], ref[1], ref[2], None))
        else:
            fp = ref[0]
            for item in ref[1:]:
                sn, sk_raw = item.split(":", 1)
                sk, _, br_s = sk_raw.partition("#")
                br = int(br_s) if br_s.isdigit() else None
                out.append((fp, sn, sk, br))
    return out


def _theorem_used_tokens(info: LeanDeclInfo) -> frozenset[str]:
    used = set(info.body_tokens)
    bmap = dict(info.binder_type_tokens)
    for b in info.binders:
        if b in info.body_tokens:
            used.update(bmap.get(b, ()))
    return frozenset(used)


def extract_obligs_from_lean(
    repo_root: Path,
    lean_refs: tuple[Any, ...],
    kind: str,
    slot_roles: tuple[str, ...],
    carrier_req: Any = None,
    claim_fields: Any = (),
    role_aliases: dict[str, str] | None = None,
    branch_index: int | None = None,
) -> Obligs:
    c_fields = frozenset(claim_fields)
    c_req = frozenset(carrier_req) if carrier_req is not None else None
    refs = _expand_lean_refs(lean_refs)
    if not refs:
        return Obligs(kind, (), frozenset(), c_req or frozenset(), c_fields, ("UnknownPred",))
    infos = tuple(
        extract_lean_decl(
            repo_root, fp, sn, sk,
            branch_index=(branch_index if idx == 0 and branch_index is not None else br),
        )
        for idx, (fp, sn, sk, br) in enumerate(refs)
    )
    for info in infos:
        if not info.ok:
            bad_ast = tuple(t for t in info.forbidden_hits if t in FORBIDDEN_AST_KINDS)
            return Obligs(
                kind, (), frozenset(), c_req or frozenset(), c_fields,
                bad_ast if bad_ast else ("UnknownPred",),
            )
    primary = infos[0]
    aliases = role_aliases or {}
    if kind == "ForallTelescope":
        if primary.symbol_kind == "structure":
            return Obligs(
                kind, (), frozenset(), c_req or frozenset(), c_fields, ("UnknownPred",),
            )
        binders = primary.binders
        used_set = frozenset(
            b for b in binders if aliases.get(b, b) in primary.body_tokens
        )
        if c_req is None:
            c_req = frozenset(
                b for b in binders if aliases.get(b, b) in primary.type_tokens
            )
        return Obligs(kind, binders, used_set, c_req, c_fields)
    if kind == "FiniteStruct":
        if primary.symbol_kind != "structure":
            return Obligs(
                kind, (), frozenset(), c_req or frozenset(), c_fields, ("UnknownPred",),
            )
        binders = primary.binders
        proof_toks: set[str] = set()
        for info in infos[1:]:
            proof_toks.update(_theorem_used_tokens(info))
        candidates = set(binders) | set(slot_roles) | set(c_fields)
        used_set = frozenset(r for r in candidates if aliases.get(r, r) in proof_toks)
        if c_req is None:
            c_req = frozenset(binders) - c_fields
        return Obligs(kind, binders, used_set, c_req, c_fields)
    return Obligs(kind, (), frozenset(), c_req or frozenset(), c_fields, ("UnknownPred",))


def _verify_anchor_str(repo_root: Path, anchor: str) -> bool:
    if not is_nonempty_str(anchor) or anchor.count(":") < 2:
        return False
    fp, sn, sk = anchor.split(":", 2)
    return extract_lean_decl(repo_root, fp, sn, sk).ok


def mk_lean_use(
    use_id: str,
    defaults: tuple[str, str, str, str, str],
    target_claim: str,
    dom_spec: Any,
    slot_specs: tuple[tuple[str, ...], ...],
    lean_cfg: tuple[Any, ...],
    checker: tuple[str, str, str],
    edges: tuple[tuple[str, str], ...] | None = None,
) -> UseDecl:
    repo_root, refs, kind, c_fields = lean_cfg[:4]
    aliases = lean_cfg[4] if len(lean_cfg) > 4 else None
    c_req = lean_cfg[5] if len(lean_cfg) > 5 else None
    branch_idx = lean_cfg[6] if len(lean_cfg) > 6 else None
    ob = extract_obligs_from_lean(
        repo_root, refs, kind, tuple(s[1] for s in slot_specs),
        c_req, c_fields, aliases, branch_index=branch_idx,
    )
    resolved_dom = _build_domain(dom_spec, repo_root=repo_root)
    return mk_use(
        use_id, defaults, target_claim, resolved_dom, slot_specs, ob, checker, edges=edges,
    )


@dataclass(frozen=True)
class WallTaint:
    has_s2: bool = False
    has_s3: bool = False
    has_u: bool = False
    has_eff: bool = False

    @property
    def pure_s1(self) -> bool:
        return not (self.has_s2 or self.has_s3 or self.has_u or self.has_eff)

    @classmethod
    def from_flags(cls, flags: int | None) -> WallTaint:
        if not flags:
            return cls()
        return cls(
            bool(flags & TAINT_S2), bool(flags & TAINT_S3),
            bool(flags & TAINT_U), bool(flags & TAINT_EFF),
        )

    def join(self, other: WallTaint) -> WallTaint:
        return WallTaint(
            self.has_s2 or other.has_s2, self.has_s3 or other.has_s3,
            self.has_u or other.has_u, self.has_eff or other.has_eff,
        )

    def discharge_eff(self, termination_proved: bool) -> WallTaint:
        if not termination_proved:
            return self
        return WallTaint(self.has_s2, self.has_s3, self.has_u, False)


@dataclass(frozen=True)
class OpenSlot:
    slot_id: str
    role: str
    slot_ty: str
    override_target_ref: str | None = None
    override_epoch: str | None = None
    override_scope: str | None = None
    override_unit: str | None = None
    override_source: str | None = None
    override_tag: str | None = None
    taint_flags: int | None = None
    eff_termination_proved: bool | None = None


@dataclass(frozen=True)
class ResolvedSlot:
    slot_id: str
    target_ref: str
    epoch: str
    role: str
    scope: str
    unit: str
    source: str
    slot_ty: str
    tag: str
    taint: WallTaint

    def is_complete_keys(self) -> bool:
        req = (
            self.slot_id, self.target_ref, self.epoch, self.role,
            self.scope, self.unit, self.source, self.slot_ty,
        )
        return all(is_nonempty_str(f) for f in req) and self.tag in VALID_TAGS

    def binding_id(self) -> tuple[str, str, str, str, str, str, str]:
        return (
            self.target_ref, self.epoch, self.role,
            self.scope, self.unit, self.source, self.slot_ty,
        )


@dataclass(frozen=True)
class CheckerRecord:
    checker_id: str
    soundness_anchor: str | None
    residual_assumptions: tuple[str, ...]


@dataclass(frozen=True)
class Obligs:
    kind: str
    binders: tuple[str, ...]
    proof_used: frozenset[str]
    carrier_req: frozenset[str]
    claim_fields: frozenset[str]
    expr_kinds: tuple[str, ...] | None = None


@dataclass(frozen=True)
class AdmittedDomain:
    domain_id: str
    init_pred_name: str
    non_empty_witness: dict[str, Any] | None
    domain_rules: dict[str, tuple[str, Any]]
    init_cover_ok: bool = False
    invariant_w_ok: bool = False
    init_cover_anchor: str = ""
    invariant_w_anchor: str = ""


@dataclass(frozen=True)
class UseDecl:
    use_id: str
    target_ref: str
    stage_epoch: str
    scope: str
    unit: str
    source: str
    target_claim: str
    admitted_domain: AdmittedDomain
    open_slots: tuple[OpenSlot, ...]
    dep_edges: tuple[tuple[str, str], ...]
    obligs: Obligs
    checker: CheckerRecord
    actual_in_d_slot_id: str
    default_tag: str = "验"
    m4_risk_authorized: bool | None = None


@dataclass(frozen=True)
class PhiVerdict:
    passed: bool
    fence_allowed: bool
    use_state: str
    pre_gates: dict[str, bool]
    slot_verdicts: dict[str, str]
    wall_taint: WallTaint
    reasons: tuple[str, ...]


def _build_domain(dom_spec: Any, repo_root: Path | None = None) -> AdmittedDomain:
    if isinstance(dom_spec, AdmittedDomain):
        return dom_spec
    if len(dom_spec) == 4:
        return AdmittedDomain(*dom_spec, False, False, "", "")
    if len(dom_spec) == 6 and isinstance(dom_spec[4], str) and isinstance(dom_spec[5], str):
        did, ipred, wit, rules, ca, ia = dom_spec
        ok_c = repo_root is not None and _verify_anchor_str(repo_root, ca)
        ok_i = repo_root is not None and _verify_anchor_str(repo_root, ia)
        return AdmittedDomain(did, ipred, wit, rules, ok_c, ok_i, ca, ia)
    if len(dom_spec) == 6:
        return AdmittedDomain(*dom_spec, "", "")
    if len(dom_spec) == 8:
        return AdmittedDomain(*dom_spec)
    return AdmittedDomain("", "", None, {}, False, False, "", "")


def mk_use(
    use_id: str,
    defaults: tuple[str, str, str, str, str],
    target_claim: str,
    dom_spec: Any,
    slot_specs: tuple[tuple[str, ...], ...],
    obligs_spec: (
        Obligs | tuple[str, tuple[str, ...], frozenset[str], frozenset[str], frozenset[str]]
    ),
    checker: tuple[str, str, str],
    actual_in_d_slot_id: str | None = None,
    edges: tuple[tuple[str, str], ...] | None = None,
) -> UseDecl:
    t_ref, epoch, scope, unit, source = defaults
    cid, anchor, res = checker
    slots = tuple(OpenSlot(*s) for s in slot_specs)
    act_id = actual_in_d_slot_id or next(
        (s.slot_id for s in slots if s.role == "actual_in_d"), ""
    )
    dep_edges = edges if edges is not None else tuple(
        (act_id, s.slot_id) for s in slots if s.slot_id != act_id
    )
    obligs = obligs_spec if isinstance(obligs_spec, Obligs) else Obligs(*obligs_spec)
    return UseDecl(
        use_id=use_id, target_ref=t_ref, stage_epoch=epoch, scope=scope,
        unit=unit, source=source, target_claim=target_claim,
        admitted_domain=_build_domain(dom_spec),
        open_slots=slots, dep_edges=dep_edges, obligs=obligs,
        checker=CheckerRecord(cid, anchor, (res,)),
        actual_in_d_slot_id=act_id,
    )


def _pick(override: str | None, default: str) -> str:
    return override if override is not None else default


def resolve_slot(slot: OpenSlot, decl: UseDecl) -> tuple[ResolvedSlot, bool]:
    flags_ok = slot.taint_flags is None or (
        is_strict_int(slot.taint_flags) and slot.taint_flags >= 0
    )
    eff_ok = False if slot.eff_termination_proved is None else slot.eff_termination_proved
    eff_bool = isinstance(eff_ok, bool)
    taint = (
        WallTaint.from_flags(slot.taint_flags).discharge_eff(eff_ok if eff_bool else False)
        if flags_ok else WallTaint()
    )
    res = ResolvedSlot(
        slot.slot_id,
        _pick(slot.override_target_ref, decl.target_ref),
        _pick(slot.override_epoch, decl.stage_epoch),
        slot.role,
        _pick(slot.override_scope, decl.scope),
        _pick(slot.override_unit, decl.unit),
        _pick(slot.override_source, decl.source),
        slot.slot_ty,
        _pick(slot.override_tag, decl.default_tag),
        taint,
    )
    return (res, flags_ok and eff_bool)


def eval_domain_rules(
    state: dict[str, Any] | None,
    rules: dict[str, tuple[str, Any]],
) -> tuple[bool, list[str]]:
    if state is None:
        return (False, ["missing_state"])
    errs: list[str] = []
    for field, (op, target) in rules.items():
        if field not in state:
            errs.append(f"missing_domain_field:{field}")
            continue
        val = state[field]
        if op == "eq" and val != target:
            errs.append(f"domain_eq_fail:{field}")
        elif op == "gt" and (not is_strict_int(val) or not (val > target)):
            errs.append(f"domain_gt_fail:{field}")
        elif op == "ge" and (not is_strict_int(val) or not (val >= target)):
            errs.append(f"domain_ge_fail:{field}")
        elif op == "in" and val not in target:
            errs.append(f"domain_in_fail:{field}")
        elif op not in ("eq", "gt", "ge", "in"):
            errs.append(f"domain_unknown_op:{op}")
    return (len(errs) == 0, errs)


def check_dag_acyclic(nodes: set[str], edges: tuple[tuple[str, str], ...]) -> list[str]:
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for src, dst in edges:
        if src == dst:
            return []
        adj.setdefault(src, []).append(dst)
        adj.setdefault(dst, [])
    state: dict[str, int] = {}
    order: list[str] = []

    def dfs(u: str) -> bool:
        state[u] = 1
        for v in adj.get(u, []):
            st = state.get(v, 0)
            if st == 1 or (st == 0 and not dfs(v)):
                return False
        state[u] = 2
        order.append(u)
        return True

    for n in sorted(adj):
        if state.get(n, 0) == 0 and not dfs(n):
            return []
    return order


def parse_restricted_obligs(
    use_decl: UseDecl,
) -> tuple[bool, list[str], dict[str, ResolvedSlot]]:
    errs: list[str] = []
    resolved: dict[str, ResolvedSlot] = {}
    slot_roles: set[str] = set()
    seen_bindings: set[tuple[str, str, str, str, str, str, str]] = set()
    for slot in use_decl.open_slots:
        res, meta_ok = resolve_slot(slot, use_decl)
        if not meta_ok or not res.is_complete_keys():
            errs.append(f"incomplete_open_slot:{slot.slot_id}")
        if res.slot_id in resolved:
            errs.append(f"duplicate_slot_id:{res.slot_id}")
        bid = res.binding_id()
        if bid in seen_bindings:
            errs.append(f"duplicate_binding_id:{slot.slot_id}")
        seen_bindings.add(bid)
        resolved[res.slot_id] = res
        slot_roles.add(res.role)
    if not is_nonempty_str(use_decl.actual_in_d_slot_id) or (
        use_decl.actual_in_d_slot_id not in resolved
    ):
        errs.append("missing_actualInD_slot")
    ob = use_decl.obligs
    binder_names: set[str] = set()
    if ob.kind in FORBIDDEN_AST_KINDS:
        errs.append(f"obligs_forbidden_top:{ob.kind}")
    elif ob.kind not in ALLOWED_OBLIGS_TOP:
        errs.append(f"obligs_unsupported_top:{ob.kind}")
    elif ob.kind == "ForallTelescope":
        for raw_b in ob.binders:
            bname, _, bty = raw_b.partition(":")
            if not is_nonempty_str(bname) or bname in binder_names:
                errs.append(f"invalid_binder:{bname}")
            if bname == use_decl.target_claim:
                errs.append("target_claim_in_premise")
            if bty and bname in bty:
                errs.append(f"self_dependent_binder:{bname}")
            binder_names.add(bname)
    elif ob.kind == "FiniteStruct":
        for f in ob.binders:
            if f not in resolved and f not in slot_roles:
                errs.append(f"undeclared_struct_field:{f}")
            if f == use_decl.target_claim:
                errs.append("target_claim_in_premise")
            binder_names.add(f)
    if ob.expr_kinds is not None:
        for ek in ob.expr_kinds:
            if ek in FORBIDDEN_AST_KINDS:
                errs.append(f"obligs_forbidden_kind:{ek}")
            elif ek not in ALLOWED_EXPR_KINDS:
                errs.append(f"obligs_unknown_kind:{ek}")
    missing_claim = sorted(ob.claim_fields - ob.proof_used)
    if missing_claim:
        errs.append(f"claim_fields_unused_in_proof:{','.join(missing_claim)}")
    carrier_avail = binder_names | slot_roles if ob.kind == "FiniteStruct" else binder_names
    missing_carrier = sorted(ob.carrier_req - carrier_avail)
    if missing_carrier:
        errs.append(f"carrier_fields_undeclared:{','.join(missing_carrier)}")
    return (len(errs) == 0, errs, resolved)


def fold_slot_receipts(
    slot: ResolvedSlot,
    receipts: tuple[ReceiptRecord, ...],
    seq_now: int,
) -> tuple[str, int | None, list[str]]:
    matching = [
        rec for rec in receipts
        if rec.seq <= seq_now and not rec.withdrawn
        and (rec.valid_until_seq is None or seq_now <= rec.valid_until_seq)
        and is_nonempty_str(rec.slot_ref) and rec.slot_ref == slot.slot_id
    ]
    if not matching:
        return ("Unresolved", None, [f"missing_slot_receipt:{slot.slot_id}"])
    errs: list[str] = []
    supports: list[ReceiptRecord] = []
    refutes: list[ReceiptRecord] = []
    inconsistents: list[ReceiptRecord] = []
    for rec in matching:
        if (
            rec.target_ref != slot.target_ref
            or rec.unit != slot.unit
            or rec.window != slot.epoch
        ):
            errs.append(f"slot_binding_mismatch:{slot.slot_id}")
        elif rec.polarity == "inconsistent":
            inconsistents.append(rec)
        elif rec.polarity == "refute":
            refutes.append(rec)
        elif rec.polarity == "support":
            if rec.standing != "LI" or not rec.verified or rec.stale:
                errs.append(f"slot_non_li_or_stale:{slot.slot_id}")
            elif rec.pre_reg_epoch >= rec.receipt_epoch or rec.pre_reg_seq >= rec.seq:
                errs.append(f"slot_prereg_order:{slot.slot_id}")
            elif not rec.eval_data_isolated:
                errs.append(f"slot_not_isolated:{slot.slot_id}")
            else:
                supports.append(rec)
        else:
            errs.append(f"slot_unknown_polarity:{slot.slot_id}")
    if inconsistents:
        latest_inc = max(inconsistents, key=lambda r: r.seq)
        return ("Inconsistent", latest_inc.seq, [f"slot_inconsistent:{slot.slot_id}"])
    if refutes:
        latest_ref = max(refutes, key=lambda r: r.seq)
        return ("Refuted", latest_ref.seq, [f"slot_refuted:{slot.slot_id}"])
    if errs or not supports:
        return ("Unresolved", None, errs or [f"no_valid_slot_support:{slot.slot_id}"])
    return (max(supports, key=lambda r: r.seq).strength, None, [])


def eval_use(
    repo_root: Path,
    ledger_spec: LedgerTargetSpec,
    use_decl: UseDecl,
    receipts: tuple[ReceiptRecord, ...],
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
    seq_now: int,
    actual_state: dict[str, Any] | None,
    eval_data_isolated: bool = True,
) -> PhiVerdict:
    reasons: list[str] = []
    base = evaluate_d_ledger(repo_root, ledger_spec, receipts, req, norms, brakes, seq_now)
    if not base.passed:
        reasons.extend(base.reasons)
    ast_ok, ast_errs, resolved = parse_restricted_obligs(use_decl)
    if not ast_ok:
        reasons.extend(ast_errs)
    dom = use_decl.admitted_domain
    nonempty_ok, ne_errs = eval_domain_rules(dom.non_empty_witness, dom.domain_rules)
    init_name_ok = is_nonempty_str(dom.domain_id) and is_nonempty_str(dom.init_pred_name)
    gate_a = (
        init_name_ok
        and dom.non_empty_witness is not None
        and bool(dom.domain_rules)
        and nonempty_ok
    )
    if not gate_a:
        reasons.extend(ne_errs or ["gate_domainNonEmpty_fail"])
    anchors_ok = (
        _verify_anchor_str(repo_root, dom.init_cover_anchor)
        and _verify_anchor_str(repo_root, dom.invariant_w_anchor)
    )
    gate_b = (
        isinstance(dom.init_cover_ok, bool) and dom.init_cover_ok
        and isinstance(dom.invariant_w_ok, bool) and dom.invariant_w_ok
        and anchors_ok
    )
    if not gate_b:
        reasons.append("gate_universalInitCover_fail")
    topo = check_dag_acyclic(set(resolved), use_decl.dep_edges)
    prereg_ok = all(
        r.pre_reg_epoch < r.receipt_epoch and r.pre_reg_seq < r.seq
        for r in receipts if r.seq <= seq_now and not r.withdrawn
    )
    claim_in_slots = any(s.role == use_decl.target_claim for s in resolved.values())
    gate_c = bool(topo) and prereg_ok and eval_data_isolated and not claim_in_slots
    if not gate_c:
        reasons.append("gate_antiCircularity_fail")
    actual_state_ok, act_errs = eval_domain_rules(actual_state, dom.domain_rules)
    slot_verdicts: dict[str, str] = {}
    node_taints: dict[str, WallTaint] = {}
    refute_seqs: list[int] = []
    for sid, rslot in resolved.items():
        verdict, ref_seq, s_errs = fold_slot_receipts(rslot, receipts, seq_now)
        slot_verdicts[sid] = verdict
        node_taints[sid] = rslot.taint
        if ref_seq is not None:
            refute_seqs.append(ref_seq)
        reasons.extend(s_errs)
    av = slot_verdicts.get(use_decl.actual_in_d_slot_id)
    actual_rec_ok = av in ("FormallyProved", "CheckedOnFiniteDomain", "EmpiricallySupported")
    gate_d = actual_state_ok and actual_rec_ok
    if not gate_d:
        reasons.extend(act_errs or ["gate_actualInD_fail"])
    children_of: dict[str, list[str]] = {}
    for parent, child in use_decl.dep_edges:
        children_of.setdefault(parent, []).append(child)
    for nid in topo:
        for ch in children_of.get(nid, []):
            node_taints[nid] = node_taints.get(nid, WallTaint()).join(
                node_taints.get(ch, WallTaint())
            )
            ch_v = slot_verdicts.get(ch)
            if ch_v == "Inconsistent":
                slot_verdicts[nid] = "Inconsistent"
                reasons.append(f"taint_propagated_inconsistent:{ch}->{nid}")
            elif ch_v == "Refuted" and slot_verdicts.get(nid) != "Inconsistent":
                slot_verdicts[nid] = "Refuted"
                reasons.append(f"taint_propagated_refuted:{ch}->{nid}")
            elif (
                ch_v == "Unresolved"
                and slot_verdicts.get(nid) not in ("Inconsistent", "Refuted")
            ):
                slot_verdicts[nid] = "Unresolved"
                reasons.append(f"taint_propagated_unresolved:{ch}->{nid}")
    total_taint = WallTaint()
    for wt in node_taints.values():
        total_taint = total_taint.join(wt)
    pre_gates = {
        "domainNonEmpty": gate_a, "universalInitCover": gate_b,
        "antiCircularity": gate_c, "actualInD": gate_d,
    }
    if any(v == "Inconsistent" for v in slot_verdicts.values()):
        return PhiVerdict(
            False, False, "Inconsistent", pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    if any(v == "Refuted" for v in slot_verdicts.values()) or refute_seqs:
        seq_late = max(refute_seqs) if refute_seqs else seq_now
        return PhiVerdict(
            False, False, f"Reopened(Refuted, {seq_late})",
            pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    if total_taint.has_eff:
        reasons.append("wall_taint_undischarged_eff")
        return PhiVerdict(
            False, False, "Incomplete", pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    if (
        not ast_ok or not base.passed or not all(pre_gates.values())
        or any(v == "Unresolved" for v in slot_verdicts.values())
    ):
        return PhiVerdict(
            False, False, "Incomplete", pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    if not total_taint.pure_s1:
        reasons.append("wall_taint_non_s1")
        if not bool(use_decl.m4_risk_authorized):
            return PhiVerdict(
                False, False, "Incomplete", pre_gates, slot_verdicts, total_taint, tuple(reasons),
            )
        return PhiVerdict(
            True, True, "ValidWithAssumed", pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    if any(v == "ExternallyAssumed" for v in slot_verdicts.values()):
        return PhiVerdict(
            True, bool(use_decl.m4_risk_authorized), "ValidWithAssumed",
            pre_gates, slot_verdicts, total_taint, tuple(reasons),
        )
    return PhiVerdict(True, True, "Valid", pre_gates, slot_verdicts, total_taint, tuple(reasons))
