"""Regenerate the eight test records from the current law and check the byte oracle."""
import json
from pathlib import Path
import sys

wen = Path(__file__).resolve().parents[3]
law, group, *ids = sys.argv[1:]
vectors = wen / "spec/kernel_vectors"
cert = wen / "tests/kernel0/closed_cert"
sys.path[:0] = [str(vectors), str(cert)]
import check_vectors as codec
import source_descriptions as source


def twin(rows):
    # The alternative in dong's two_roots_one_face source fixture shares one
    # step under a let. Reuse the corpus transcription for all other forms.
    original = (wen / "wen-native/01_c1_four_laws.wenz").read_text()
    decl = source.declaration(original, "闭蕴破证")
    binders = decl[decl.index(":") - 1]
    proof = (wen / "crates/daoli-wen-dong/tests/data/closed_cert_proof_b.wenz").read_text()
    proof = "\n".join(line for line in proof.splitlines() if not line.lstrip().startswith(";"))
    tag, (name, _, ty, _, value), body = source.declaration("(出 律 藏 B|B " + proof + ")", "B")[-1]
    assert tag == "若"
    context = []
    domains = []
    for var, _, dom in binders:
        domains.append(source.term(dom, context))
        context.append(var)
    path = {"let": [source.term(ty, context), source.term(value, context),
                    source.term(body, [*context, name])]}
    for dom in reversed(domains):
        path = {"lam": [dom, path]}
    return {"name": "闭蕴破证", "description": {**rows["closed-cert"]["description"], "body": path}}


def migration_rows(record_file):
    ledger = json.loads((wen / "spec/kernel_migration.json").read_text())
    meta = json.loads((vectors / law / "LAW.json").read_text())
    law_id = codec.sha(codec.law_bytes(meta)).hex()
    assert ledger["status"] == "complete" and ledger["law_revision"] == meta["revision"]
    rows = {(row["manifest"]["unit"], row["old"]["item_index"]): row for row in ledger["items"]}
    assert len(rows) == len(ledger["items"])

    def emit(row, public="", hidden=""):
        new, manifest = row["new"], row["manifest"]
        assert new["law"] == law_id
        print(manifest["unit"], *manifest["names"], new["face"], new["root"],
              public, hidden, sep="\t")

    with Path(record_file).open() as stream:
        for line in stream:
            unit, index, public, hidden = line.rstrip("\n").split("\t")
            row = rows.pop((unit, int(index)))
            assert row["admission"] in ("accept", "accepted")
            emit(row, public, hidden)
    for row in rows.values():
        assert row["admission"] == "alias_not_submitted"
        emit(row)


if group == "migration":
    migration_rows(ids[0])
elif group in ("cert", "cert-twin"):
    rows = {p.stem: json.loads(p.read_text()) for p in cert.glob("*.json")}
    ids = list(rows["manifest"]["items"])
    meta = json.loads((vectors / law / "LAW.json").read_text())
    if group == "cert-twin":
        rows["closed-cert-b"] = twin(rows)
        ids.append("closed-cert-b")
    oracle = codec.Vectors(rows, meta)
    for i in ids:
        r = rows[i]
        public, hidden, face, root, _ = oracle.record(i)
        parts = [v.hex() for v in (public, hidden, face, root)]
        if i != "closed-cert-b":
            assert parts == [r["public_hex"], r["hidden_hex"],
                             r["face"]["digest_hex"], r["root"]["digest_hex"]]
        print(i, r["name"], *parts, sep="\t")
else:
    for i in ids:
        r = json.loads((vectors / law / (i + ".json")).read_text())
        print(i, r.get("name", i), r["public_hex"], r["hidden_hex"],
              r["face"]["digest_hex"], r["root"]["digest_hex"], sep="\t")
