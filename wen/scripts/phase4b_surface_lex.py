"""A concrete UTF-8 dictionary for each canonical PRC2 vocabulary.

Each accepting trie leaf is a lexical unit. The dictionary routes are checked
constructor by constructor by Lean. Nonprinting foreign-mode tags live under
0xff, which can never start a Unicode scalar in valid UTF-8 text.
"""
from dataclasses import dataclass

STYLES = ("math", "zh", "ascii")
ATOMS = ("p", "globalV0", "localVar", "agent", "exactSummary", "leN")
STARTS = ("neg", "quant")
QUALIFIED_AGENT = "«core.subj.agent»(subject:=person, pred:=hide)"
SUMMARY = {"math": "拟确[L, q]", "zh": "以 q 确拟 L", "ascii": "exact_summary[L, q]"}


def vocabulary(style):
    native = {
        "math": ("¬(", "∀ v1 : Prop, ", " ↔ ", "0 ≤[n] 1"),
        "zh": ("非(", "凡 v1 : Prop，", " 即且仅即 ", "0 于尺 n 不逾 1"),
        "ascii": ("~(", "forall v1 : Prop, ", " <-> ", "0 <=[n] 1"),
    }
    neg, quant, iff, scale = native[style]
    table = {}
    words = ("P", "v0", "v1", "人蔽" if style == "zh" else QUALIFIED_AGENT, SUMMARY[style], scale + ")")
    for atom, word in zip(ATOMS, words):
        table[f"atom_{atom}"] = word.encode("utf-8")
    table.update(openIff=b"(", close=b")")
    for i, dialect in enumerate(STYLES):
        for j, (kind, word) in enumerate(zip(STARTS, [neg, quant])):
            table[f"start_{dialect}_{kind}"] = word.encode("utf-8") if dialect == style else bytes([255, 3*i+j])
        table[f"iffOp_{dialect}"] = iff.encode("utf-8") if dialect == style else bytes([255, 3*i+2])
    table["bad"] = bytes([255, 255])
    return table


def recursor(kind, branches, arg=None, motive=None):
    call = kind + ".rec " + ("(motive := " + motive + ") " if motive else "")
    return "(" + call + " ".join("(" + b + ")" for b in branches) + ((" " + arg) if arg else "") + ")"


def dispatch(style, case, *, dependent=False):
    def motive(ref):
        return (f"(fun {ref[0]} => WordRoute_{style} ({ref[1]}))" if dependent else None)
    atoms = recursor("Atom", [case("atom_"+a) for a in ATOMS], "a", motive(("a", ".atom a")))
    def unary(d):
        return recursor("Unary", [case(f"start_{d}_{k}") for k in STARTS],
                        motive=motive(("u", f".start .{d} u")))
    start = recursor("Surface", [unary(d) for d in STYLES],
                     motive=("(fun d => (u : Unary) → WordRoute_"+style+" (.start d u))" if dependent else None))
    op = recursor("Surface", [case(f"iffOp_{d}") for d in STYLES],
                  motive=motive(("d", ".iffOp d")))
    return recursor("UnitText", ["fun a => "+atoms, start, case("openIff"),
                                op, case("close"), case("bad")],
                    motive=(f"(fun u => WordRoute_{style} u)" if dependent else None))


def token(key):
    if key.startswith("atom_"):
        return "(.atom ."+key.split("_")[1]+")"
    if key.startswith("start_"):
        _, style, op = key.split("_")
        return f"(.start .{style} .{op})"
    if key.startswith("iffOp_"):
        return "(.iffOp ."+key.split("_")[1]+")"
    return "."+key


def bits(word):
    return "".join(format(byte, "08b") for byte in word)


def push_bits(binary, tail):
    for bit in reversed(binary):
        tail = f"(Bits.{['zero', 'one'][int(bit)]} {tail})"
    return tail


def word_term(word, tail="Bits.nil"):
    for byte in reversed(word):
        tail = f"(octet{byte} {tail})"
    return tail


def spelling_source():
    tables = {s:vocabulary(s) for s in STYLES}
    octets = sorted({n for table in tables.values() for w in table.values() for n in w})
    rows = ["namespace SurfaceMachine", "noncomputable section"]
    for n in octets:
        rows.append(f"def octet{n} (tail : Bits) : Bits := {push_bits(bits(bytes([n])), 'tail')}")
    for s, table in tables.items():
        rows.append(f"def spelling_{s} : UnitText → Bits :=\n  " + dispatch(s, lambda k:word_term(table[k])))
    rows.append("def physicalSpelling : Surface → UnitText → Bits :=\n  "+
                recursor("Surface", ["spelling_"+s for s in STYLES]))
    return "\n".join(rows+["end","end SurfaceMachine",""])


@dataclass
class Edge:
    path: str
    dest: str


def dictionary_definitions(style):
    table = vocabulary(style)
    rows, entries = [], {}
    # Trie shape and all routes are generated from the physical bytes. The
    # dependent constructor arguments check each route against the actual trie.
    def visit(paths, name):
        if len(paths)==1 and paths[0][0]=="":
            unit = token(paths[0][1])
            entries[name] = ("leaf", unit)
            rows.append(f"def {name} : Trie := .emit {unit}")
            return
        if any(p=="" for p,_ in paths):
            raise ValueError(f"non-prefix-free vocabulary at {paths!r}")
        edges=[]
        for digit in "01":
            matching = [(p[1:],k) for p,k in paths if p.startswith(digit)]
            if not matching:
                edges.append(None)
                continue
            pref = matching[0][0]
            for p,_ in matching[1:]:
                while not p.startswith(pref):
                    pref = pref[:-1]
            child = name + digit
            visit([(p[len(pref):],k) for p,k in matching],child)
            edge = Edge(pref, child)
            edges.append(edge)
            if pref:
                # A compact trie splits at arbitrary bit positions; edge words
                # can begin between octets of the original UTF-8 string.
                rows.append(f"def {child}span : Bits := {push_bits(pref, 'Bits.nil')}")
                rows.append(f"def {child}edge : Trie := spanTrie {child}span {child}")
        entries[name]=("branch",edges)
        rows.append(f"def {name} : Trie := .fork "+' '.join(edge_name(e) for e in edges))

    def edge_name(edge):
        return ("Trie.invalid" if edge is None else edge.dest + ("edge" if edge.path else ""))
    root="tr_"+style
    visit([(bits(v),k) for k,v in table.items()],root)
    left,right=map(edge_name,entries[root][1])
    rows.append(f"abbrev WordRoute_{style} := Route {left} {right}")
    def route(key, path):
        unit=token(key)
        def follow(name,p,first):
            kind,data=entries[name]
            if kind=="leaf":
                if p or data!=unit: raise ValueError(key)
                return f"(Path.stop {unit})"
            i=int(p[0]); edge=data[i]
            if not p[1:].startswith(edge.path): raise ValueError(key)
            child=follow(edge.dest,p[1+len(edge.path):],False)
            if edge.path:
                child=f"(spanPath {edge.dest}span {edge.dest} {unit} {child})"
            if first:
                return f"(Route.{['zero','one'][i]} {child})"
            return f"(Path.{['zero','one'][i]} {edge_name(data[0])} {edge_name(data[1])} {unit} {child})"
        return follow(root,path,True)
    for k,v in table.items():
        rows.append(f"def route_{style}_{k} : WordRoute_{style} {token(k)} :=\n  {route(k,bits(v))}")
    rows.append(f"def routes_{style} : ∀ u, WordRoute_{style} u :=\n  "+dispatch(style,lambda k: "route_"+style+"_"+k,dependent=True))
    rows.append(f"def dict_{style} : Dictionary := .trie {left} {right} routes_{style}")
    return rows


def realization_source():
    helpers = """namespace SurfaceMachine
noncomputable section
def spanTrie (word : Bits) (t : Trie) : Trie :=
  Bits.rec t (fun _ next => .fork next .invalid) (fun _ next => .fork .invalid next) word

def spanPath (word : Bits) (t : Trie) (u : UnitText) (p : Path t u) : Path (spanTrie word t) u :=
  Bits.rec (motive := fun s => Path (spanTrie s t) u) p
    (fun _ next => Path.zero _ _ _ next) (fun _ next => Path.one _ _ _ next) word
"""
    rows=["set_option maxRecDepth 4096", "set_option maxHeartbeats 3000000", helpers]
    for s in STYLES:
        rows.extend(dictionary_definitions(s))
    rows.append("def physicalDictionary : Surface → Dictionary := "+
                recursor("Surface",["dict_"+s for s in STYLES]))
    rows.append("""def realizedWord (s : Surface) (u : UnitText) : Bits :=
  Dictionary.rec (fun _ _ routes => routeBits (routes u) .nil) (physicalDictionary s)

theorem physical_dictionary_spelling (s : Surface) (u : UnitText) :
    realizedWord s u = physicalSpelling s u := by
  cases s <;> cases u with
  | atom a => cases a <;> rfl
  | start d x => cases d <;> cases x <;> rfl
  | iffOp d => cases d <;> rfl
  | openIff | close | bad => rfl

end
end SurfaceMachine
""")
    return spelling_source()+"\n"+"\n".join(rows)


def verification_sources():
    """Return a complete Init-only source and its separately checked bridge oracle."""
    from pathlib import Path

    scripts = Path(__file__).resolve().parent
    compact = scripts / "cert_sources"
    rich = (scripts.parent / "proofs/TriSurfaceRoundtrip.lean").read_text(encoding="utf-8")
    machine = (compact / "Surface.lean").read_text(encoding="utf-8").removeprefix("import Init\n")
    rules = (compact / "SurfaceScope.lean").read_text(encoding="utf-8")
    theorem = (compact / "SurfaceTheorem.lean").read_text(encoding="utf-8")
    correspondence = (compact / "SurfaceCorrespondence.lean").read_text(encoding="utf-8")
    oracle = (scripts / "oracles/SurfaceCorrespondence.lean").read_text(encoding="utf-8")
    return "\n".join([rich, machine, rules, realization_source(), theorem, correspondence]), oracle
