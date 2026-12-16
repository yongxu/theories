# Preserved Unmerged Branch Snapshots (`history/branches/`)

`history/branches/` brings public-safe pure-text **diff overlays relative to each branch's `merge-base`** (NOT full repo copies!) of the four historically significant unmerged branches onto `main` HEAD (sanitized for host paths, `.ignore`-silent, zero binaries, SHA-256 verified in [`MANIFEST.json`](MANIFEST.json)). Only files added or modified relative to each branch's `merge-base` with `main` are unpacked here — to reconstruct or compile a full branch working tree, inspect or check out the corresponding `refs/salvage/*` snapshot listed below.

> **Provenance & Unreviewed-Files Notice (`kernel0` `137138470c`)**: Commit `137138470cf086fde3a7dc73c186de78877ec54c` (`refs/salvage/20261212-ready-two-keys`) explicitly carries the commit message:
> `"Local recovery only, 2026-12-12 two-keys (unreviewed working files, retain provenance, do not publish)"`.
> Treat those `1,136` recovered files as unreviewed historical working files preserved strictly for provenance and audit — never cite or publish them as reviewed main-spine deliverables without independent verification.

---

## Snapshot Inventory (`1,353` files, `16.10 MB` — diff overlays vs. `merge-base`)

| Snapshot Folder | Source Ref(s) | Exact Commit SHA(s) & Merge-Base | Files | Bytes | Role & Provenance |
|---|---|---|---:|---:|---|
| **`kernel0-20261211/`** | `refs/salvage/20261212-ready-two-keys` + `fork/k0-lean` (`k0-lean-overlay/`) | `137138470cf086fde3a7dc73c186de78877ec54c` (`merge-base` `48cc60e810`) + `75e867d1290bdcb855930482ceb7d46b1362bf76` | `1,139` | `13,067,406` | Diff overlay of the paused Dec 11 `KERNEL-0` M2 dual-key clean-room stack (`daoli-wen-kernel`, `daoli-wen-kernel-b`, `kernel_vectors`, all 13 `two_keys` working files — `1,136` files from `137138470c` carrying `"Local recovery only / unreviewed working files / do not publish"` provenance, plus `3` `daoli-wen-lean` overlay files from `fork/k0-lean` `75e867d129`). Atlas card: `sub-wen-kernel0-parked-m2`. |
| **`organizing-action-20261216/`** | `codex/organizing-action` (`refs/salvage/20261216-organizing-action-head`) | `c95dc6406b89c5cb300ca783b5ea054798324154` (`merge-base` `1a7ad589e8`) | `141` | `717,346` | Diff-overlay point-in-time read-only snapshot (`128` `.lean`, `12` `.md`, `1` `.sh` under `organizing-action/`) from the active Dec 15–16 multi-scale writing/thought inquiry. *(Note: the live worktree on branch `codex/organizing-action` remains active for ongoing development.)* Atlas card: `sub-branch-codex-organizing-action`. |
| **`wen4-syntax-metaphor-ops-20261210/`** | `antigravity/wen4-syntax-metaphor-ops-20261210` (`refs/salvage/20261210-wen4-syntax-metaphor-ops`) | `8ce46bac130c3220ec783dbfa8eec83aa1dae38b` (`merge-base` `98ad20bdf3`) | `54` | `2,659,967` | Diff overlay of the unmerged Dec 10 Wen 4.0 syntax & metaphor algebra branch (`SyntaxAndAnalogy.lean`, `metaphor_yu.rs`, `syntax_ops.rs`, corpus 19–23/22b). Atlas card: `sub-wen4-syntax-metaphor-ops`. |
| **`meos1-multi-eig-eos-tube-20261210/`** | `antigravity/meos1-multi-eig-eos-tube-20261210` (`refs/salvage/20261216-meos1-multi-eig-eos-tube`) | `29d6783ebdd7e5b955bac604e56fef43bd0aeb9a` (`merge-base` `7795f5572a`) | `19` | `440,159` | Diff overlay of the unmerged Dec 10 `MEOS1` multi-eigenvalue edge-of-stability tube formalization & pre-registered experiment suite (`MultiEigenvalueEoSTube.lean`, `multi-eig-eos-tube-lab/` — `6/7 VERIFIED, 1/7 DEFEATED`). Atlas card: `sub-meos1-multi-eig-eos-tube`. |

---

## Lookup & Isolation Rules

1. **`.ignore`-silent**: Covered by [`history/.ignore`](../.ignore) (`*`), so routine searches and builds ignore `history/branches/` completely.
2. **Fast CLI query** (matches `branch_snapshot`, `path`, `source_path`, `source_ref`, `source_commit`, and `orig_blob_sha`, plus aliases such as `kernel-0` ↔ `kernel0` and `MEOS1` ↔ `meos1`):
   ```bash
   python3 -B -O history/query.py --branches kernel-0 --limit 10
   python3 -B -O history/query.py --branches 29d6783ebd --limit 10
   python3 -B -O history/query.py --branches organizing-action --limit 10
   python3 -B -O history/query.py --all daoli-wen-kernel-b --limit 10
   ```
3. **Diff overlays, not standalone build roots**: Because each folder stores only the branch's added/modified files relative to its `merge-base`, unchanged parent files are intentionally omitted. Use `git show <source_ref>:<source_path>` when inspecting surrounding unchanged context.
4. **Zero live build dependency**: Active code under `formal/`, `wen/`, `mirror/`, and `empirical/` must never import or build files directly from `history/branches/`. To revive a component onto live `main`, promote and verify a minimal clean module into its active home with full tests.

See also: [History Home](../README.md) · [Pieces Manifest](../pieces/MANIFEST.json) · [Salvage Index](../SALVAGE-INDEX.json) · [Raw Archive Guide](../RAW-ARCHIVE.md)
