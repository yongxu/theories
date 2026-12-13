"""Replay the saved decoder cases, then check a separate change of schedule."""
import json
import os
import re
import subprocess
import sys
from copy import deepcopy
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
COMMIT = "c7fca166a4308f646a05ad6b95838b572edcce2e"
BASE = ("experiments/integrated-correction/general-framework/generative-basis/"
        "mathematical-abstraction/acquisition/feedback/recipe-grounding")
MODULES = ("GenerativeCore", "RemainingDependency", "CalibrationRevision",
           "RecipeGrounding", "RecipeNative")
SAMPLE = ("mismatch_identity_learned", "old_report_error_identity_learned",
          "mode_dependent_transducer")


def archived(path, digest):
    data = subprocess.check_output(["git", "show", f"{COMMIT}:{path}"], cwd=ROOT)
    assert sha256(data).hexdigest() == digest, path
    return data


def unpack(tmp):
    receipt = json.loads(archived(f"{BASE}/formal/verification.json",
                                  "4372d2762dba04b1ee83747e4e0877eea1f3d02aac65a2538e236bb90d1f37ae"))
    assert receipt["status"] == "passed" and receipt["coverage"]["theorem_count"] == 800
    hashes = receipt["source_hashes"]
    results = f"{BASE}/results.json"
    book = json.loads(archived(results, hashes[results]))
    for path, digest in book["source_hashes"].items():
        target = tmp / path
        assert target.resolve().is_relative_to(tmp)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(archived(path, digest))
    for mod in MODULES:
        name = mod + ".lean"
        path, = (p for p in hashes if Path(p).name == name)
        (tmp / name).write_bytes(archived(path, hashes[path]))

    # Read only the saved states/configurations. No proof from the generated
    # fixture is copied. Reconstruct their histories from the original rules.
    fixture = archived(receipt["generated_fixture"], receipt["generated_fixture_sha256"])
    lines = fixture.decode().splitlines()
    parents = ("calibration_break", "false_dependence", "law_01_learned")
    starts = (*SAMPLE, "mismatch_inversion_learned", "old_report_error_inversion_learned")
    names = {n + s for n in starts for s in ("_config", "_s18")}
    names |= {"parent_" + n + s for n in parents for s in ("", "_config")}
    selected = [x for x in lines if x.startswith("def ") and x.split()[1] in names]
    assert len(selected) == len(names) == 16 and {x.split()[1] for x in selected} == names
    (tmp / "SavedStarts.lean").write_text("\n".join(lines[:5] + selected + ["end RecipeSaved", ""]))
    return book["cases"]


def records(trace):
    return [dict(e, state={k: v for k, v in e["state"].items()
                           if k not in ("native", "physical_transducer")}) for e in trace]


def original(model, cases):
    by = {x["name"]: x for x in cases}
    assert len(by) == len(cases) == 33
    for case in cases:
        assert model.run(case["name"], **case["parameters"]) == case, case["name"]
    unseen = ("unobserved", "retained")
    blocked = "funding:calibration_retention"
    for stem, diagnosis in (("mismatch", "same_setting_discrepancy"),
                            ("old_report_error", "old_weak_report_contradicted"),
                            ("positive", "unobserved")):
        learned = by[stem + "_inversion_learned"]
        raw = by[stem + "_raw_clamped"]
        assert learned["trace"] == by[stem + "_inversion_conventional"]["trace"]
        assert learned["status"] == raw["status"] == "complete"
        assert learned["trace"][:13] == raw["trace"][:13]
        event = deepcopy(learned["trace"][13])
        assert event["kind"] == "formed_decoder_read"
        event["state"]["controller"]["contact"][2] ^= 1
        assert event == raw["trace"][13]
        actual = [(c["final"]["controller"]["diagnosis"], c["retention_status"])
                  for c in (learned, raw)]
        expected = ([unseen, ("old_weak_report_contradicted", blocked)]
                    if stem == "positive" else [(diagnosis, blocked), unseen])
        assert actual == expected
    a, b, c = (records(by[name]["trace"]) for name in SAMPLE)
    assert a[:19] == b[:19] == c[:19] and b == c and len(c) == 27
    assert [by[n]["final"]["native"]["load"] for n in SAMPLE] == [0, 0, 10]
    print("33 archived cases matched, including denials and all 27 visible records of the pair.")
    return by


def prepare(run):
    ctrl = run.controller
    run.assemble()
    run.reference(0)
    run.reference(1)
    run.readiness()
    run.activate()
    run.reader.full_contact(run.old_controller["selected"])
    run.decode()
    ctrl.write(full=True)
    ctrl.filter(full=True)
    ctrl.revise_application()
    ctrl.propose()
    ctrl.commit()


def probe(run, setting, repeat=False):
    if repeat or setting != run.native["relay"]:
        run.reader.command(setting)
    run.reader.challenge()
    run.reader.weak_contact()
    return run.controller.contact[2]


def denied_retention(model, run):
    try:
        run.controller.retain()
    except model.d.Halt as error:
        assert str(error) == "funding:calibration_retention"
    else:
        raise AssertionError("unexpected retention")


def counterfactuals(model, by):
    prefix = [records(by[k]["trace"][:19])
              for k in (SAMPLE[0], "old_report_error_inversion_learned")]
    outcomes = {}
    for b, z, d, w in product((0, 1), repeat=4):
        faulty = [i for i, bit in enumerate((z, w)) if i != bit]
        fault = ("flip", "both" if len(faulty) == 2 else faulty[0]) if faulty else None
        parent = model.previous.prior.run("alternative", law=(z, w), full_law=(0, d), fault=fault)
        params = dict(by[SAMPLE[0]]["parameters"])
        # Match the given calibration. Choose the use channel so that
        # the controller always records zero for the delivered shipment.
        params.update(transducer=[b, 1 - b], use_map=[d ^ b, 1 ^ d ^ b])
        del params["parent"], params["wait"]
        base = model.Continuation(parent, **params)
        prepare(base)
        assert records(base.trace) == prefix[b] and base.native["load"] == 10 * d
        assert base.a.fuel * 65536 == 95715 and base.native["relay"] == 1
        keep = deepcopy(base)
        keep.controller.retain()
        assert keep.a.fuel * 65536 == 33131
        run = deepcopy(base)
        one = probe(run, 1)
        assert run.a.fuel * 65536 == 61737 and one == (d ^ w ^ b)
        denied_retention(model, deepcopy(run))
        run.decode()
        zero = probe(run, 0)
        assert run.a.fuel * 65536 == 9081 and zero == (d ^ z ^ b)
        row = run.recipe["wires"][0]
        assert row == b and run.recipe["address"] == one
        outcomes[b, z, d, w] = (run.controller.full_record[2], run.recipe["address"], zero)
        assert (one ^ row, zero ^ row) == (d ^ w, d ^ z)
        denied_retention(model, run)
        if not z:
            assert (zero ^ row, zero ^ run.recipe["address"]) == (d, w)
            # The shortcut is right on the three saved cases only.
            shortcut = (0, 1) if (one ^ row) else (zero ^ row, zero ^ row)
            assert (shortcut != (d, w)) == (d == 1 and w == 0)
        for first in (0, 1):
            run = deepcopy(base)
            try:
                probe(run, first, repeat=True)
                probe(run, 1 - first, repeat=True)
            except model.d.Halt as error:
                assert str(error) == "funding:fresh_weak_contact" and run.a.fuel * 65536 == 9141
            else:
                raise AssertionError("two commands and two reads unexpectedly funded")
    assert outcomes[1, 0, 0, 0] == outcomes[0, 0, 1, 0] == (0, 1, 1)
    print("8 physical triples under both calibration tables reproduced using the original tariff.")


# Compile only the dependency chain used here. Invoke Lean in formal/ so
# that it selects the project's pinned toolchain, with an empty output tree.
def verify(tmp):
    env = dict(os.environ, LEAN_PATH=str(tmp), LEAN_NUM_THREADS="1")
    env.pop("ELAN_TOOLCHAIN", None)
    formal = ROOT / "formal"

    def compile_module(root, stem):
        output = tmp / (stem + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        return subprocess.check_output(
            ["lean", "-j1", "-DwarningAsError=true", "-R", str(root), "-o", str(output),
             str(root / (stem + ".lean"))],
            cwd=formal, env=env, text=True, stderr=subprocess.STDOUT,
        )

    for name in ("Meta", "Arithmetic", "Unfolding", "Observation"):
        compile_module(formal, "Dao/Core/" + name)
    for name in (*MODULES, "SavedStarts"):
        compile_module(tmp, name)
    proofs = {
        "UseSignal": "fromZero bothIff actualIff relativeIff discrepancy thirdSymbol",
        "ContactChoice": ("reached probes price attained opens fromAssay originals common "
                          "singlePrice exactBudget retention paid keepAddress answerableIff viaAddress "
                          "invertedReached invertedOriginals sameScale withCell lostScale"),
    }
    for name, items in proofs.items():
        log = compile_module(HERE, name)
        expected = {f"{name}.{item}" for item in items.split()}
        for row in log.splitlines():
            hit = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", row)
            assert hit and hit[1] in expected, row
            if hit[2]:
                assert set(hit[2].split(", ")) <= {"propext", "Quot.sound"}, row
            expected.remove(hit[1])
        assert not expected, expected
        print(f"{name}: {len(items.split())} named reports checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O. This check requires assertions.")
    with TemporaryDirectory(prefix="contact-check-") as path:
        tmp = Path(path).resolve()
        saved = unpack(tmp)
        sys.path.insert(0, str(tmp / BASE))
        import model

        counterfactuals(model, original(model, saved))
        try:
            verify(tmp)
        except subprocess.CalledProcessError as error:
            print(error.output, file=sys.stderr)
            raise
