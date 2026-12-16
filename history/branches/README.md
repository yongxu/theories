# Preserved Unmerged Branch Snapshots (`history/branches/`)

`history/branches/` brings the complete pure-text source code and design snapshots of the four historically significant unmerged branches onto `main` HEAD (sanitized for host paths, `.ignore`-silent, zero binaries, SHA-256 verified in [`MANIFEST.json`](MANIFEST.json)). This ensures that a clean checkout of `main` preserves all divergent experiments and clean-room engines without relying on machine-local Git branches.

---

## Snapshot Inventory (`1,353` files, `16.10 MB`)

| Snapshot Folder | Source Ref(s) | Exact Commit SHA(s) | Files | Bytes | Role & Provenance |
|---|---|---|---:|---:|---|
| **`kernel0-20261211/`** | `refs/salvage/20261212-ready-two-keys` + `fork/k0-lean` (`k0-lean-overlay/`) | `137138470cf086fde3a7dc73c186de78877ec54c` + `75e867d1290bdcb855930482ceb7d46b1362bf76` | `1,139` | `13,067,406` | Complete paused Dec 11 `KERNEL-0` M2 dual-key clean-room stack (`daoli-wen-kernel`, `daoli-wen-kernel-b`, `kernel_vectors`, all 13 `two_keys` working files, plus the 3 `daoli-wen-lean` overlay files from `fork/k0-lean`). |
| **`organizing-action-20261216/`** | `codex/organizing-action` | `c95dc6406b89c5cb300ca783b5ea054798324154` | `141` | `717,346` | Point-in-time read-only snapshot (`128` `.lean`, `12` `.md`, `1` `.sh` under `organizing-action/`) from the active Dec 15–16 multi-scale writing/thought inquiry. *(Note: the live worktree on branch `codex/organizing-action` remains active for ongoing development.)* |
| **`wen4-syntax-metaphor-ops-20261210/`** | `antigravity/wen4-syntax-metaphor-ops-20261210` | `8ce46bac130c3220ec783dbfa8eec83aa1dae38b` | `54` | `2,659,967` | Unmerged Dec 10 Wen 4.0 syntax & metaphor algebra branch (`SyntaxAndAnalogy.lean`, `metaphor_yu.rs`, `syntax_ops.rs`, corpus 19–23/22b). |
| **`meos1-multi-eig-eos-tube-20261210/`** | `antigravity/meos1-multi-eig-eos-tube-20261210` | `29d6783ebdd7e5b955bac604e56fef43bd0aeb9a` | `19` | `440,159` | Unmerged Dec 10 `MEOS1` multi-eigenvalue edge-of-stability tube formalization & experiment suite (`MultiEigenvalueEoSTube.lean`, `multi-eig-eos-tube-lab/`). |

---

## Lookup & Isolation Rules

1. **`.ignore`-silent**: Covered by [`history/.ignore`](../.ignore) (`*`), so routine searches and builds ignore `history/branches/` completely.
2. **Fast CLI query**:
   ```bash
   python3 -B -O history/query.py --branches kernel0 --limit 10
   python3 -B -O history/query.py --branches organizing-action --limit 10
   python3 -B -O history/query.py --json --branches meos1
   ```
3. **Zero live build dependency**: Active code under `formal/`, `wen/`, `mirror/`, and `empirical/` must never import or build files directly from `history/branches/`. To revive a component onto live `main`, promote and verify a minimal clean module into its active home with full tests.

See also: [History Home](../README.md) · [Pieces Manifest](../pieces/MANIFEST.json) · [Raw Archive Guide](../RAW-ARCHIVE.md)
