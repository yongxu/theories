"""Non-normative transcription aid for these eight bracketed .wenz declarations.

Compare their source-derived descriptions with the corpus. Source names only live
here and in display metadata. This helper defines neither canonical bytes nor typing.
"""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[2] / "wen-native"
FILES = {
    "00_c0_bootstrap.wenz": [
        ("空", "empty"), ("非", "not"), ("合", "and"),
        ("合左", "and-left"), ("合右", "and-right"),
    ],
    "01_c1_four_laws.wenz": [("框", "box"), ("闭", "closed"), ("闭蕴破证", "closed-cert")],
}
NAMES = dict(pair for declarations in FILES.values() for pair in declarations)
SELECTORS = {"合立": ("and", {"ctor": 0}), "合归": ("and", "rec")}


def declaration(source, name):
    start = re.search(r"^\(出 (?:体|用|律) (?:透|藏) " + name + r"\|", source, re.M).start()
    tokens = iter(re.findall(r"[()\[\]]|[^\s()\[\]]+", source[start:]))

    def group(closing):
        result = []
        for token in tokens:
            if token == closing:
                return result
            if token in ("(", "["):
                result.append(group({"(": ")", "[": "]"}[token]))
            elif token in (")", "]"):
                raise ValueError(f"{name}: unexpected {token}")
            else:
                result.append(token)
        raise ValueError(f"{name}: truncated declaration")

    assert next(tokens) == "("
    return group(")")


def reference(name, levels):
    target, selector = SELECTORS.get(name, (NAMES.get(name), "item"))
    if target is None:
        raise ValueError(f"unknown source reference {name}")
    return {"ref": {"to": target, "sel": selector, "levels": levels}}


def level(v):
    return {"零": "zero", "u": {"param": 0}}[v]


def term(expr, context=()):
    if isinstance(expr, str):
        if expr == "理境":
            return {"sort": "zero"}
        if expr in context:
            return {"var": context[::-1].index(expr)}
        return reference(expr, [])
    head, *rest = expr
    if head == "型":
        return {"sort": {"succ": level(rest[0])}}
    if head == "@":
        return reference(rest[0], list(map(level, rest[1:])))
    if head == "箭":
        return term(["全", [["_", ":", a] for a in rest[:-1]], rest[-1]], context)
    if head in ("全", "函"):
        domains = []
        for name, _, ty in rest[0]:
            domains.append(term(ty, context))
            context = (*context, name)
        body = term(rest[1], context)
        op = "pi" if head == "全" else "lam"
        for domain in reversed(domains):
            body = {op: [domain, body]}
        return body
    if head == "析":
        # The only match in this cone splits And A B into its two proof fields.
        major, _, motive, branch = rest
        ctor, (left, right), _, body = branch
        assert ctor == "合立"
        minor = ["函", [[left, ":", "A"], [right, ":", "B"]], body]
        return term([["@", "合归", "零"], "A", "B", motive, minor, major], context)
    fun = term(head, context)
    for arg in rest:
        fun = {"app": [fun, term(arg, context)]}
    return fun


def describe(source, cn):
    decl = declaration(source, cn)
    sep = decl.index(":")
    binders = decl[sep - 1]
    d = {"universes": int(["u"] in decl), "visibility": {"透": "shown", "藏": "hidden"}[decl[2]],
         "discriminator": None, "posits_declared": []}
    if decl[1] != "体":
        return {**d, "kind": "definition", "signature": term(["全", binders, decl[sep + 1]]),
                "body": term(["函", binders, decl[sep + 3]])}

    context = ()
    params = []
    for name, _, ty in binders:
        params.append(term(ty, context))
        context = (*context, name)
    ctors = []
    for _, _, fields, _, result in decl[sep + 2:]:
        assert result == [cn, *context]
        scope = context
        ordinary = []
        for name, _, ty in fields:
            ordinary.append({"ordinary": term(ty, scope)})
            scope = (*scope, name)
        ctors.append({"fields": ordinary, "indices": []})
    english = decl[3].split("|")[1]
    return {**d, "kind": "family", "discriminator": {"text": f"C1-LOGIC/{english}"},
            "params": params, "indices": [], "sort": term(decl[sep + 1])["sort"], "constructors": ctors}


if __name__ == "__main__":
    for filename, declarations in FILES.items():
        source = (SOURCE / filename).read_text()
        for cn, vector in declarations:
            expected = json.loads((HERE / f"{vector}.json").read_text())["description"]
            if describe(source, cn) != expected:
                raise SystemExit(f"{filename}: {cn} description differs from {vector}.json")
    print("Eight corpus descriptions match their bracketed source declarations.")
