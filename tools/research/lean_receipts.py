"""Read nested source bindings without rewriting frozen Lean receipts."""
from pathlib import PurePosixPath
import re


def normalize_sources(receipt: dict, module: str, own_source: str) -> dict:
    """Return a validated in-memory legacy view, or the unchanged legacy receipt.

    Any legacy binding field selects the existing strict validation path. Nested
    receipts bind only the files they actually hash; no dependency hashes are
    inferred from current files. Callers still check status, toolchain and bytes.
    """
    if any(key in receipt for key in ('bridge_module', 'source_paths', 'source_sha256')):
        return receipt
    # Unversioned nested receipts use package-relative module paths; schemas 3 and 4
    # use paths relative to the Lean workspace. Never reinterpret a version.
    package_relative = 'schema_version' not in receipt
    if not package_relative and receipt.get('schema_version') not in (3, 4):
        return receipt
    if not isinstance(module, str) or not module or receipt.get('package') != module:
        raise ValueError('nested receipt package does not match manifest module')
    modules = receipt.get('modules')
    if not isinstance(modules, dict) or not modules:
        raise ValueError('nested receipt requires nonempty modules object')
    paths, hashes = {}, {}
    for name, entry in modules.items():
        if not isinstance(name, str) or not name or not isinstance(entry, dict):
            raise ValueError('invalid nested module entry')
        path, digest = entry.get('file'), entry.get('sha256')
        if (not isinstance(path, str) or not path or '\\' in path
                or PurePosixPath(path).is_absolute() or '..' in PurePosixPath(path).parts
                or str(PurePosixPath(path)) != path or not path.endswith('.lean')):
            raise ValueError(f'invalid nested source path for {name}')
        if not isinstance(digest, str) or not re.fullmatch(r'[0-9a-f]{64}', digest):
            raise ValueError(f'invalid nested source sha256 for {name}')
        if package_relative:
            if (name != module and not name.startswith(module + '.')) or path != name.replace('.', '/') + '.lean':
                raise ValueError(f'package-relative source does not match module {name}')
            if PurePosixPath(own_source).name != module + '.lean':
                raise ValueError('package-relative manifest source does not match package')
            path = str(PurePosixPath(own_source).parent / path)
        if path in paths.values():
            raise ValueError(f'duplicate nested source path: {path}')
        paths[name], hashes[name] = path, digest
    owners = [name for name, path in paths.items() if path == own_source]
    if len(owners) != 1:
        raise ValueError('nested receipt does not uniquely bind manifest source')
    if module in paths and paths[module] != own_source:
        raise ValueError('nested package alias conflicts with manifest source')
    paths[module], hashes[module] = own_source, hashes[owners[0]]
    return dict(receipt, bridge_module=module, source_paths=paths, source_sha256=hashes)
