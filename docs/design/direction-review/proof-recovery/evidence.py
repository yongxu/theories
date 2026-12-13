"""Follow old proof_bindings, then look for unlisted work in package receipts."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import PurePosixPath
import json
import posixpath
import re

from sources import RESULTS


def keys(path):
    if not path.startswith("/"):
        raise ValueError(f"Expected a nonempty JSON pointer {path}")
    return [s.replace("~1", "/").replace("~0", "~") for s in path.split("/")[1:]]


def pointer(data, path):
    for key in keys(path):
        if isinstance(data, list):
            if not key.isdecimal() or str(int(key)) != key:
                raise ValueError(f"Invalid array index in {path}")
            data = data[int(key)]
        else:
            data = data[key]
    return data


def completed_builds(receipt):
    rows = receipt.get("builds")
    return (isinstance(rows, list) and bool(rows) and receipt.get("accepted") is True
            and receipt.get("source_hashes_stable") is True and not failed(receipt)
            and all(isinstance(row, dict) and row.get("passed") is True
                    and not failed(row) for row in rows))


def nested_lean(receipt):
    """The sufficiency experiments record their Lean run separately from the game."""
    lean = receipt.get("lean")
    if (isinstance(lean, dict) and lean.get("status") == "passed" and not failed(lean)
            and isinstance(lean.get("modules"), list) and lean["modules"]
            and all(isinstance(m, dict) and m.get("clean") is True and m.get("exit_code") == 0
                    and not failed(m) for m in lean["modules"])):
        return lean
    return None


def by_module(receipt):
    if lean := nested_lean(receipt):
        return by_module(lean)
    if isinstance(receipt.get("lean"), dict) and "modules" in receipt["lean"]:
        return {}
    items = receipt.get("modules", receipt.get("builds"))
    if items is None and isinstance(receipt.get("source_sha256"), dict):
        hashes = receipt["source_sha256"]
        key = receipt.get("module")
        if key is None and len(hashes) == 1 and listed(receipt):
            key = next(iter(hashes))
        if key in hashes:
            return {key: dict(receipt, source_sha256=hashes[key])}
    if items is None and isinstance(receipt.get("source_path"), str) and "module" in receipt:
        return {receipt["module"]: receipt}
    if items is None and isinstance(receipt.get("source_sha256"), str):
        return {"source": receipt}
    if isinstance(items, dict):
        result = {k: v for k, v in items.items() if isinstance(v, dict)}
        # verify_daoli_ucic.py:294–302 uses the suffix for the module table,
        # but the full module name for the source and its digest.
        if receipt.get("package") == "DaoliUCIC":
            return {k if k.startswith("DaoliUCIC.") else "DaoliUCIC." + k: v
                    for k, v in result.items()}
        return result
    if isinstance(items, list):
        result = {}
        for i, m in enumerate(items):
            if not isinstance(m, dict):
                continue
            key = m.get("module", str(i))
            if key in result:
                raise ValueError(f"Ambiguous module {key}")
            result[key] = m
        # In the applicability run the final build prints the missing reports
        # for earlier modules. Only use the audited inventory to assign owners.
        if items is receipt.get("builds") and "declaration_audit" in receipt:
            grouped = receipt.get("declaration_audit", {})
            owners = grouped.get("inventory_by_module", {})
            names = [name for group in owners.values() for name in group]
            pairs = [(name, deps) for row in result.values()
                     for name, deps in row.get("axioms_by_declaration", {}).items()]
            audits = dict(pairs)
            # The reporting build does not own all the names that it prints.
            result = {key: {k: v for k, v in row.items() if k != "axioms_by_declaration"}
                      for key, row in result.items()}
            if (completed_builds(receipt) and owners and owners.keys() <= result.keys()
                    and len(names) == len(pairs) == len(audits)
                    and set(names) == audits.keys() == set(grouped.get("complete_inventory", []))
                    and all(row.get("audit_complete") is True for row in result.values())):
                for key, group in owners.items():
                    result[key] = dict(result[key], audits={name: audits[name] for name in group})
        return result
    return {}


def module_key(receipt, link):
    """A module array index and the last component of a digest pointer differ."""
    parts = keys(link["sha256_pointer"])
    if parts[0] == "modules" and len(parts) == 3:
        key = parts[1]
        if isinstance(receipt["modules"], list):
            return receipt["modules"][int(key)].get("module", key)
        return key
    if parts[0] in ("source_sha256", "sources"):
        return parts[1] if len(parts) > 1 else "source"
    raise ValueError(f"Unknown source reference {parts}")


def resolve_key(modules, key, digest):
    """Some receipts identify a dependency only by path. Never guess among copies."""
    if key in modules:
        return key
    candidates = [k for k, m in modules.items()
                  if m.get("source_sha256", m.get("sha256")) == digest]
    return candidates[0] if len(candidates) == 1 else key


def printed_dependencies(output):
    """Lean may wrap one #print axioms report over several physical lines."""
    found = {}
    for report in re.split(r"(?m)(?=^')", output):
        if not report.strip():
            continue
        line = " ".join(report.split())
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",
                             line)
        if not match or match[1] in found:
            raise ValueError(f"Malformed or duplicate report {line}")
        name, deps = match.groups()
        found[name] = sorted(s.strip() for s in deps.split(",")) if deps else []
    return found


def compiler_audits(module):
    """Some receipts retain the compiler's complete output but list only exceptions."""
    output = module.get("compiler_output")
    exceptions = module.get("nonempty_audits")
    if (not isinstance(output, str) or not isinstance(exceptions, dict)
            or module.get("clean") is not True or module.get("exit_code") != 0
            or module.get("forbidden_axioms") or module.get("forbidden_source")
            or module.get("unaudited_new_declarations")):
        return {}
    try:
        found = printed_dependencies(output)
    except ValueError:
        return {}
    if (len(found) != module.get("audits") or any(not isinstance(v, list) or
            not all(isinstance(a, str) for a in v) for v in exceptions.values())
            or {n: ds for n, ds in found.items() if ds} != {n: sorted(v) for n, v in exceptions.items()}):
        return {}
    return found


def audit_lists(module):
    """Support the old per-name audit formats. Numbers alone never supply names."""
    def pairs():
        yield from compiler_audits(module).items()
        rows = module.get("theorem_audits")
        if (isinstance(rows, list) and len(rows) == module.get("audit_count")
                and all(isinstance(row, dict) and isinstance(row.get("theorem"), str)
                        and isinstance(row.get("axioms"), list)
                        and all(isinstance(a, str) for a in row["axioms"]) for row in rows)
                and len({row["theorem"] for row in rows}) == len(rows)):
            for row in rows:
                yield row["theorem"], row["axioms"]
        empty = module.get("empty_axiom_audits")
        if isinstance(empty, list):
            for name in empty:
                yield name, []
        for key in ("public_symbols", "standard_axiom_audits", "standard_dependency_audits", "audits"):
            entries = module.get(key)
            if isinstance(entries, dict):
                yield from entries.items()
            elif key == "audits" and isinstance(entries, list):
                for entry in entries:
                    if isinstance(entry, dict):
                        yield (entry.get("name", entry.get("declaration")),
                               entry.get("axioms", entry.get("dependencies")))

    result = {}
    for name, deps in pairs():
        if isinstance(name, str) and isinstance(deps, list):
            if name in result and set(result[name]) != set(deps):
                raise ValueError(f"Conflicting axiom audits for {name}")
            result[name] = deps
    return result


def listed(module):
    decls = module.get("declarations")
    names = set()
    if isinstance(decls, list):
        names.update(d["name"] for d in decls if isinstance(d, dict) and "name" in d)
        names.update(d for d in decls if isinstance(d, str))
    for field in ("authored", "authored_theorems", "theorems", "audited_declarations"):
        value = module.get(field)
        if isinstance(value, (dict, list)):
            names.update(k for k in value if isinstance(k, str))
            names.update(k["name"] for k in value if isinstance(k, dict) and "name" in k)
    return names | audit_lists(module).keys()


def dependencies(module):
    result = audit_lists(module)
    for field in ("axiom_dependencies", "axioms_by_declaration", "authored_theorems"):
        deps = module.get(field)
        if isinstance(deps, dict):
            for name, v in deps.items():
                if isinstance(v, list):
                    if name in result and set(result[name]) != set(v):
                        raise ValueError(f"Conflicting axiom lists for {name}")
                    result[name] = v
    authored = module.get("authored")
    if isinstance(authored, dict):
        for name, v in authored.items():
            if isinstance(v, dict) and isinstance(v.get("axioms"), list):
                if name in result and set(result[name]) != set(v["axioms"]):
                    raise ValueError(f"Conflicting authored axioms for {name}")
                result[name] = v["axioms"]
    return result


def failed(data):
    lean = data.get("lean")
    return ((isinstance(lean, dict) and "modules" in lean and nested_lean(data) is None) or
            any(data.get(k) for k in ("source_changed_during_run", "proof_holes", "custom_axioms",
                "native_decide_used", "forbidden_axioms", "forbidden_source",
                "unaudited_new_declarations")) or
            any(data.get(k) is False for k in ("passed", "accepted", "source_hashes_stable",
                "source_unchanged_during_check", "audit_complete", "clean_dependency_audit",
                "inputs_unchanged", "checked", "clean", "audit_order_matches")) or
            data.get("exit_code", 0) != 0 or
            data.get("status", "passed") != "passed" or data.get("kernel_checked") is False or
            data.get("build_status", "passed") != "passed")


def unique_suffix(name, actual):
    """A lookup clue only. Never pass this off as an exact name match."""
    matches = [n for n in actual if n.endswith("." + name)]
    return matches[0] if len(matches) == 1 else None


def bound(record, link, digest, receipt, receipt_hash, module):
    """Check roles, both file hashes, the two JSON pointers and listed declarations."""
    refs = {x["path"]: x for x in record["references"]}
    proof, check = refs[link["source"]], refs[link["receipt"]]
    success = link["success_value"]
    names, actual = set(proof.get("declarations", [])), listed(module)
    module_hash = module.get("source_sha256", module.get("sha256"))
    if not (proof["role"] == "proof" and check["role"] == "receipt"
            and digest == proof["sha256"] == pointer(receipt, link["sha256_pointer"])
            and receipt_hash == check["sha256"]
            and (success is True or success == "passed")
            and type(pointer(receipt, link["success_pointer"])) is type(success)
            and pointer(receipt, link["success_pointer"]) == success
            and not failed(receipt) and not failed(module)
            and (module_hash is None or module_hash == digest)
            and (not isinstance(module.get("declarations"), list) or names <= actual)):
        raise ValueError(f"Unresolved archived binding {record['id']} {link['source']}")
    return names


def compiled_input(receipt, field, key, item):
    """No module table. Accept a source-only link from a build, never a generic input."""
    if field == "source_sha256":
        for log in receipt.get("commands", ()):
            if isinstance(log, dict) and log.get("returncode") == 0:
                cmd = log.get("command")
            elif receipt.get("fresh_temporary_build") is True:
                cmd = log
            else:
                continue
            if (isinstance(cmd, list) and cmd and isinstance(cmd[0], str)
                    and PurePosixPath(cmd[0]).name == "lean" and key in cmd[1:]):
                return True
    if field == "sources":
        if isinstance(item, dict) and "named_declarations" in item:
            return (receipt.get("fresh_isolated_olean_build") is True
                    and receipt.get("frozen_source_build", True) is True
                    and receipt.get("custom_axioms_or_holes") is False
                    and isinstance(item["named_declarations"], int))
        if isinstance(item, dict) and key not in receipt.get("logs", {}):
            return False
        return (bool(receipt.get("compiler_sha256")) and bool(receipt.get("checker_sha256"))
                and ("new_audits" in receipt or "per_declaration_axioms" in receipt)
                and bool(receipt.get("log_hashes") or receipt.get("logs")))
    return False


def owner(modules, key, item, field):
    """An input can only identify the like-named module, with the same bytes."""
    digest = item.get("sha256") if isinstance(item, dict) else item
    if not isinstance(digest, str) or not modules:
        return None
    if key in modules:
        row = modules[key]
        local = row.get("source_sha256", row.get("sha256"))
        if local is not None:
            return key if local == digest else None
        # These two old schemas use the module name as a foreign key.
        if (field == "source_sha256" or
                (field == "sources" and isinstance(item, dict) and "path" in item)):
            return key
        return None
    if not key.endswith(".lean"):
        return None
    # Some build manifests key source hashes by full path. A compiler log or
    # generated copy sharing this digest is not the owner of the named check.
    candidates = [k for k, m in modules.items()
                  if m.get("source_sha256", m.get("sha256")) == digest
                  and k.rsplit(".", 1)[-1] == PurePosixPath(key).stem
                  and not any(m.get(f) for f in ("source", "source_path", "file"))]
    return candidates[0] if len(candidates) == 1 else None


def single_lean(receipt):
    """Recognise the one-source Lean checks separately from general run manifests."""
    if receipt.get("kernel_checked") is True or receipt.get("clean_dependency_audit") is True:
        return True
    if not any(receipt.get(k) for k in ("lean_toolchain", "lean_version", "toolchain")):
        return False
    if any(receipt.get(k) for k in ("commands", "command", "log_sha256", "successful_log_sha256")):
        return True
    if not receipt.get("module"):
        return False
    return (isinstance(receipt.get("transitive_axiom_dependencies"), dict)
            or "with_axioms" in receipt
            or (receipt.get("sorry_ax_count") == 0 and bool(receipt.get("required_declarations_verified")))
            or (receipt.get("exact_lean") == 1 and isinstance(receipt.get("lean_audit"), dict)))


def sources_in(receipt, modules):
    """Old packages recorded the same source binding in several different places."""
    fixture = receipt.get("generated_fixture")
    if isinstance(fixture, str) and fixture.endswith(".lean"):
        key = PurePosixPath(fixture).stem
        digest = receipt.get("generated_fixture_sha256")
        if key in modules and digest and modules[key].get("source_sha256") == digest:
            yield fixture, digest, key
            # A snapshot has its own path and may differ from the later file at
            # the original path. Match only the modules this build actually owns.
            if receipt.get("source_hashes_stable") is True and isinstance(receipt.get("source_hashes"), dict):
                for path, value in receipt["source_hashes"].items():
                    module = owner(modules, path, value, "source_hashes")
                    if module and path.endswith(".lean") and isinstance(value, str):
                        yield str(PurePosixPath(fixture).parent / "snapshots" / path), value, module
    paths = receipt.get("source_paths", {})
    artifacts = receipt.get("artifact_sha256", {})
    for field in ("source_sha256", "source_hashes", "formal_sources_sha256", "sources"):
        mapping = receipt.get(field)
        if isinstance(mapping, dict):
            for key, item in mapping.items():
                assigned = owner(modules, key, item, field)
                if assigned is None:
                    if modules or not compiled_input(receipt, field, key, item):
                        continue
                    assigned = key
                if isinstance(item, dict):
                    yield item.get("path", key), item.get("sha256"), assigned
                elif isinstance(paths, dict):
                    yield paths.get(key, key), item, assigned
                    # Logs and helper scripts may also appear in an artifact table.
                    # Only a source key with its own matching .lean file qualifies.
                    if (key in modules and isinstance(artifacts, dict) and key not in paths
                            and artifacts.get(key + ".lean") == item):
                        yield key + ".lean", item, key
    digest = receipt.get("source_sha256")
    if isinstance(digest, str) and "source" in modules:
        yield receipt.get("source", receipt.get("source_file")), digest, "source"
    if (isinstance(digest, str) and isinstance(artifacts, dict) and "source" in modules
            and receipt.get("source_unchanged_during_check") is True):
        names = [k for k, v in artifacts.items() if k.endswith(".lean") and v == digest]
        if len(names) == 1:
            yield names[0], digest, "source"
    for key, module in modules.items():
        if failed(module):
            continue
        yield (module.get("source", module.get("source_path", module.get("file"))),
               module.get("source_sha256", module.get("sha256")), key)


def package_sources(receipt, path, digests, wanted, modules, *, full_digest=None):
    """Require an exact path relative to a receipt ancestor, plus matching file bytes."""
    if failed(receipt):
        return
    # Older shared-renewal checks have only the actual Lean command and exit status.
    support = "experiments/shared-renewal-capability/formal/"
    cmd = receipt.get("command")
    if (str(PurePosixPath(path).parent) + "/" == support and receipt.get("exit_code") == 0
            and isinstance(cmd, list) and len(cmd) == 2 and cmd[0] == "lean"
            and isinstance(cmd[1], str) and re.fullmatch(r"[A-Za-z0-9_]+\.lean", cmd[1])
            and receipt.get("contains_custom_axiom_declaration") is False
            and not any(receipt.get(flag) is True for flag in
                        ("contains_sorry", "contains_sorry_token", "contains_native_decide",
                         "output_contains_sorryAx"))
            and (receipt.get("contains_sorry") is False or
                 all(receipt.get(flag) is False for flag in
                     ("contains_sorry_token", "contains_native_decide", "output_contains_sorryAx")))
            and isinstance(receipt.get("source_sha256"), str) and receipt["source_sha256"] in wanted
            and digests.get(support + cmd[1]) == receipt["source_sha256"]):
        yield support + cmd[1], "source"
    if lean := nested_lean(receipt):
        receipt = lean
    connected = (receipt.get("build_status") == "passed" and receipt.get("inputs_unchanged") is True
                 and receipt.get("fresh_temporary_build") is True and bool(modules)
                 and all(row.get("checked") is True and row.get("audit_order_matches") is True
                         and row.get("exit_code") == 0 and row.get("unexpected_dependencies") == []
                         for row in modules.values()))
    if failed(receipt) or not (receipt.get("status") == "passed" or receipt.get("passed") is True
                               or completed_builds(receipt) or connected):
        return
    if modules and receipt.get("modules", receipt.get("builds")) is None and not single_lean(receipt):
        return
    # recipient-value-learning/formal/check.py:73–114 takes its sources from
    # the directory two levels above the attempt. Anchor this rule to that checker.
    root = "experiments/recipient-value-learning/formal/"
    if (receipt.get("checker_sha256") == "25ef838e08a0d9b36c7f41cc09d60b2e042405926cbf0eaa04c728973c7c4f64"
            and receipt.get("source_unchanged_during_check") is True
            and path == root + receipt.get("preserved_attempt", "") + "/audit.json"):
        for key, module in modules.items():
            command = module.get("command", [])
            name = key + ".lean"
            digest = module.get("source_sha256")
            if (not failed(module) and module.get("exit_code") == 0 and command[-1:] == [name]
                    and digest in wanted and digests.get(root + name) == digest):
                yield root + name, key
    here = PurePosixPath(path).parent
    for rel, digest, key in sources_in(receipt, modules):
        if (not isinstance(rel, str) or not rel.endswith((".lean", ".lean.txt"))
                or not isinstance(digest, str) or digest not in wanted):
            continue
        # Prefer a published module path over any generic inputs. Old packages
        # also give build-root paths such as becoming/Becoming/M.lean in receipts
        # nested under preserved-evidence, and some name just the compiled file.
        row = modules.get(key, {})
        actual = row.get("source", row.get("source_path", row.get("file")))
        if actual and actual != rel:
            continue
        primary = receipt.get("source_sha256")
        if isinstance(primary, dict) and key in primary and primary[key] != digest:
            continue
        parents = [here, PurePosixPath(".")]
        if here.is_relative_to("experiments/integrated-correction/general-framework/generative-basis"):
            if "/" in rel:
                parents.extend(p for p in here.parents if p.name in ("lean", "generative-basis")
                               or (p / PurePosixPath(rel).parts[0]) in here.parents
                               or p / PurePosixPath(rel).parts[0] == here)
            elif (receipt.get("fresh_temporary_build") is True or "checks" in here.parts
                  or key in receipt.get("compile_order", ())
                  or here.as_posix().endswith("/history/connected/inputs")):
                parents.extend(here.parents[:3])
        for parent in parents:
            full = posixpath.normpath(str(parent / rel))
            if full.startswith(("../", "/")):
                continue
            # An unrequested copy can be nearer to the build than a selected source.
            # Resolve against the archive before restricting to the requested paths.
            if (full_digest or digests.get)(full) == digest:
                if full in digests:
                    yield full, key
                break


def check_names(requests, actual, declarations):
    """Exact source references and possible namespace corrections stay separate."""
    missing = sorted(requests - actual)
    exact, nearby = defaultdict(list), defaultdict(list)
    by_leaf = defaultdict(list)
    for name in missing:
        by_leaf[name.rsplit(".", 1)[-1]].append(name)
    for line, _, _, hint in declarations:
        for name in by_leaf.get(hint.rsplit(".", 1)[-1], ()):
            if hint == name:
                exact[name].append(line)
            elif hint in actual:
                nearby[name].append({"line": line, "candidate": hint})
    return dict(not_listed=missing, exact_source_lines=dict(exact),
                check_namespace={k: v for k, v in nearby.items() if k not in exact})


def scan(old, get, digests, *, all_records=False, unresolved=None, declarations=None, mentions=None):
    """Scan original files. Do not promote a superseded or open result to checked."""
    work = defaultdict(list)
    records, statuses, bindings, named = set(), Counter(), Counter(), Counter()
    index = RESULTS + "records/"
    for path in old:
        if not path.startswith(index) or not path.endswith(".json") or "/" in path[len(index):]:
            continue
        record = json.loads(get(old[path]))
        if not isinstance(record, dict) or "references" not in record:
            continue
        statuses[record["status"]] += 1
        links = record.get("proof_bindings", [])
        if all_records and record["status"] == "recorded-checked" and not links:
            raise ValueError(f"No binding for {record['id']}")
        for link in links:
            if all_records and link["source"] not in digests:
                digests[link["source"]] = sha256(get(old[link["source"]])).hexdigest()
            if link["source"] in digests:
                work[link["receipt"]].append((record, link))
    receipts = set(work) | {p for p in old if p.lower().endswith(
        ("verification.json", "audit.json", "receipt.json"))}
    links_by_source = defaultdict(list)
    wanted = set(digests.values())
    resolved = dict(digests)

    def full_digest(source):
        if source not in resolved and source in old:
            resolved[source] = sha256(get(old[source])).hexdigest()
        return resolved.get(source)

    for path in sorted(receipts):
        raw = get(old[path])
        if mentions is not None:
            for digest in wanted.intersection(m.decode() for m in re.findall(rb'"([a-f0-9]{64})"', raw)):
                mentions[digest].append(path)
        receipt = json.loads(raw)
        if not isinstance(receipt, dict):
            if path in work:
                raise ValueError(f"Invalid receipt {path}")
            continue
        modules = by_module(receipt)
        receipt_hash = sha256(raw).hexdigest() if path in work else None
        refs = defaultdict(list)
        for record, link in work.get(path, []):
            src = link["source"]
            key = resolve_key(modules, module_key(receipt, link), digests[src])
            names = bound(record, link, digests[src], receipt, receipt_hash,
                          modules.get(key, {}))
            actual = listed(modules.get(key, {}))
            if not names:
                named["no_names_requested"] += 1
            elif key not in modules:
                named["no_matching_module_key"] += 1
            elif names <= actual:
                named["all_requested_names_listed"] += 1
            elif names <= actual | dependencies(modules[key]).keys():
                named["additional_names_in_axiom_map"] += 1
            elif not actual:
                named["no_supported_name_list"] += 1
            elif all(unique_suffix(n, actual) for n in names - actual):
                named["requires_namespace_check"] += 1
            else:
                named["incomplete_name_list"] += 1
            if unresolved is not None and names - actual:
                unresolved.append(dict(record=record["id"], source=src, receipt=path,
                                       key=key, **check_names(names, actual, (declarations or {}).get(src, ()))))
            records.add(record["id"])
            bindings[record["status"]] += 1
            refs[src, key].append((record["id"], record["status"], names))
        for src, key in package_sources(receipt, path, digests, wanted, modules, full_digest=full_digest):
            if modules and key not in modules:
                continue
            refs.setdefault((src, key), [])
        for (src, key), cites in refs.items():
            mod = modules.get(key, {})
            module_hash = mod.get("source_sha256", mod.get("sha256"))
            if failed(mod) or (module_hash is not None and module_hash != digests[src]):
                if cites:
                    raise ValueError(f"Conflicting module status in {path}")
                continue
            links_by_source[src].append((path, key, cites, listed(mod), mod.get("kernel_checked"),
                                         dependencies(mod)))
    return dict(statuses=statuses, records_with_binding=len(records), bindings=bindings,
                binding_names=named,
                receipt_files_with_binding=len(work)), links_by_source


def trace(old, get, requests):
    digests = {p: sha256(get(old[p])).hexdigest() for p in requests}
    _, links = scan(old, get, digests)
    out = defaultdict(lambda: defaultdict(list))
    for path, hints in requests.items():
        for receipt, key, cites, names, checked, axioms in links[path]:
            for name in hints:
                note = dict(receipt=receipt, source_key=key, listed=name in names,
                            kernel_checked=checked,
                            records=[dict(id=i, status=s, named=name in ns) for i, s, ns in cites])
                if name in axioms:
                    note["axiom_dependencies"] = axioms[name]
                if name not in names and (candidate := unique_suffix(name, names)):
                    note["possible_qualified_name"] = candidate
                out[path][name].append(note)
    return out


def by_source(files, links):
    """A reusable view of the same scan. Preserve name lists and audits separately."""
    for item in files:
        matches = []
        for path, key, cites, names, checked, deps in links.get(item["path"], ()):
            records = [dict(id=ref, status=status, requested=sorted(required))
                       for ref, status, required in cites]
            matches.append(dict(receipt=path, source_key=key, records=records, listed=sorted(names),
                                kernel_checked=checked, axiom_dependencies=deps))
        if any(m["records"] for m in matches):
            relation = "binding"
        elif matches:
            relation = "package"
        else:
            relation = "unmapped_yet"
        yield dict(item, relation=relation, receipts=matches)


def audit(old, files, get, show_unmapped=False, *, export=False):
    missing_names = [] if show_unmapped else None
    mentions = defaultdict(list) if show_unmapped else None
    info, links = scan(old, get, {f["path"]: f["sha256"] for f in files},
                       all_records=True, unresolved=missing_names, mentions=mentions,
                       declarations={f["path"]: f["decls"] for f in files} if show_unmapped else None)
    if export:
        return by_source(files, links)
    direct = {p for p in links if any(cites for _, _, cites, *_ in links[p])}
    recorded = {p for p in links if any(status == "recorded-checked"
                for _, _, cites, *_ in links[p] for _, status, _ in cites)}
    stats, axiom_stats, all_deps = Counter(), Counter(), Counter()
    standard = {"Classical.choice", "Quot.sound", "propext"}
    uncommon = {a for rows in links.values() for *_, deps in rows
                for axioms in deps.values() for a in axioms if a not in standard}
    unmapped = []
    for f in files:
        if f["role"] != "working-source":
            continue
        path = f["path"]
        stats["paths"] += 1
        stats["bound_paths"] += path in direct
        stats["recorded_checked_paths"] += path in recorded
        stats["additional_receipt_paths"] += path in links and path not in direct
        if path not in links:
            unmapped.append(path)
        checked, used, mentioned, deps_by_name = set(), defaultdict(set), set(), defaultdict(set)
        for _, _, _, names, kernel, deps in links.get(path, []):
            mentioned.update(names)
            for name, axioms in deps.items():
                deps_by_name[name].update(axioms)
            if kernel is True:
                checked.update(names)
                for name, axioms in deps.items():
                    used[name].update(axioms)
        for _, kind, _, hint in f["decls"]:
            if kind in ("lemma", "theorem"):
                stats["theorem_lemma_occurrences"] += 1
                stats["matching_listed_name"] += hint in mentioned
                if hint in deps_by_name:
                    others = deps_by_name[hint] - standard
                    if others:
                        all_deps["other"] += 1
                    elif deps_by_name[hint]:
                        all_deps["standard_only"] += 1
                    else:
                        all_deps["none_listed"] += 1
                if hint in checked:
                    stats["matching_name_in_kernel_checked_module"] += 1
                    stats["of_which_outside_bound_paths"] += path not in direct
                    if hint not in used:
                        axiom_stats["unknown"] += 1
                    elif not used[hint]:
                        axiom_stats["none_listed"] += 1
                    elif used[hint] <= standard:
                        axiom_stats["standard_only"] += 1
                    else:
                        axiom_stats["other"] += 1
    if show_unmapped:
        info["unmapped_yet"] = unmapped
        info["names_to_check"] = missing_names
        # This can include failed checks, unrelated reused inputs, or references
        # lacking a module path. Digest mentions are leads, never proof bindings.
        remaining = set(unmapped)
        info["digest_mentions_only"] = {f["path"]: mentions[f["sha256"]] for f in files
                                        if f["path"] in remaining and f["sha256"] in mentions}
    stats["unmapped_paths"] = len(unmapped)
    return dict(catalogue_paths=len(files), catalogue_blobs=len({f["oid"] for f in files}),
                bound_sources=len(direct), working=stats, matching_name_axioms=axiom_stats,
                all_dependency_name_matches=all_deps, other_dependencies=sorted(uncommon), **info)
