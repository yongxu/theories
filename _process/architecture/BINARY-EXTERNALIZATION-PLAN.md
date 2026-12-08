# Binary Externalization & Git LFS Migration Plan (`> 5 MB` Tracked Blobs)

*Generated read-only from `HEAD` (`ff2d94b6eb`, 8 December 2026). **Requires Ren's explicit one-shot authorization before execution** (`AGENTS.md` Rules 5 & 7: zero deletion of `sources/`, zero history rewriting or `git push` without explicit approval).*

## 1. Executive Summary

- **Scope:** All tracked Git blobs in `HEAD` strictly larger than `5,000,000` bytes (`> 5 MB` decimal): **`122` paths** (`111` unique SHA-256 blobs), totaling **`1,646,360,783` bytes (~1.65 GB)** in the working tree (`1,488,650,775` unique bytes).
- **Already in Git LFS (`git lfs ls-files`):** `sources/situated-recovery/heald-2021/originals/memory_updating_participant24.mat` (pointer in Git; `.pkl.lfs-pointer.txt` files are pointer stubs).
- **Generated JSON index addressed separately (no LFS needed):** `theories/becoming/results/data/lean-index.json` (`28,337,919` bytes in `HEAD`) shrinks to `~18.8 MB` under `tools/research/lean_catalogue.py` compact JSON (`separators=(",", ":")`), safely below `artifacts_policy.py`'s `25,000,000`-byte cap once `research.py render` runs.
- **Zero-deletion guarantee (`sources/`):** Git LFS replaces tracked Git blob objects with ~130-byte LFS pointer files while keeping every working-tree path and SHA-256 byte-for-byte identical. **No file in `sources/` is deleted, moved, or mutated.**

### Breakdown by Directory Scope

| Bucket | Files (`> 5 MB`) | Total Bytes | Notes |
|---|---:|---:|---|
| `sources/` | 54 | 940,336,430 | Imported datasets, PDFs, `.mat` recordings, `.jsonl`/`.npz`/`.xml` archives (0 deletions; LFS or external CAS) |
| `experiments/history/` | 11 | 142,061,937 | Dated experiment evaluation snapshots (`runs.jsonl`, `results.json`, `Protocol_author.doc`) |
| `output/` | 5 | 62,346,961 | Worldbuilding rendered PDFs under `worldbuilding/artifacts/friends-worldbook/output/pdf/` |
| `experiments/ (other)` | 47 | 440,889,944 | Demo `.glb` / trace JSONs, `results.json`, preserved Lean verification snapshots, `vd2` LLM logs |
| `theories/` | 3 | 42,801,845 | `lean-index.json` (shrinks to `~18.8 MB` via compact JSON) + `atlas/map.html` + `lineage` SVG/JSON |
| `_process/` | 2 | 17,923,666 | Historical workboard (`BECOMING-WORKBOARD-2026-10-11_to_2026-10-17.md` / `segments.jsonl` — text files) |
| **Total** | **122** | **1,646,360,783** | **111 unique SHA-256 blobs** |

## 2. Exact Duplicate Blobs Across Paths (`10` Groups)

Git deduplicates identical blobs in `.git/objects`, and Git LFS deduplicates them in `.git/lfs/objects` by SHA-256; external CAS/LFS migration preserves identical SHA-256s without breaking cross-references:

| Size (bytes) | SHA-256 | Copies | Paths |
|---:|---|---:|---|
| 55,441,180 | `5ebfebbd2d87632469d90d2b0e070d5d0c2c4f3c23d91394c381b2d63692a963` | 2 | `experiments/history/situated-discovery/results-evaluation/runs.jsonl`<br>`sources/20-codex-theory-sessions-2026-10-05/root-of-wisdom/work/model-adequacy/discovery-checks/inherited-evidence/runs.jsonl` |
| 22,959,981 | `a2f95afc7b9c11a88f1bf3060133c840a8b7776a0dbe1a4718e92e45930b9d4a` | 2 | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/outputs/integration-all-runs.jsonl.gz`<br>`sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/integrated-inquiry/validation/integration-all-runs.jsonl.gz` |
| 20,838,931 | `4adb1ba8719086986ada24b821a2c8acb19107d69d531cb96b0769efa45c8aca` | 2 | `experiments/circular-construction/demo/production/physics/carrier/nominal-92.928kg-trace.json`<br>`experiments/circular-construction/demo/public/assets/carrier-loaded-trace.json` |
| 11,960,467 | `bb48f245de93c59444d9a6c399145525f7aad30ce515f06e09ecc59178d618e5` | 2 | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/outputs/integration-first-seed-traces.json`<br>`sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/integrated-inquiry/validation/integration-first-seed-traces.json` |
| 8,675,610 | `ae3799d98864e1882f0cffdea6d30de3bc21950630f1e72e33802b6dabcfa223` | 2 | `experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/native-packet-correspondence.json`<br>`experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/process-law-runs/1791317545115481506/native-packet-correspondence.json` |
| 6,849,574 | `d01e8a5fea65b558182264bbf2381dd5e1de0ca2b4b2a279943e7d53c112bfb4` | 2 | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/outputs/correction-access/results/all-results.npz`<br>`sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/work/correction-access/results/all-results.npz` |
| 6,539,118 | `c5d0f366cdf1076c39acb1abcd7b0fe28d3936a7b2fe7dba43f2dbb05de69821` | 2 | `experiments/history/inquiry-renewal/results-v2/results.json`<br>`experiments/history/inquiry-renewal/results/results.json` |
| 6,401,182 | `886bae5d40b0c004297e54cd1d3696349bda5582a08ffb10567c979d02153340` | 2 | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/outputs/experiment/results/all-results.npz`<br>`sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/work/experiment/results/all-results.npz` |
| 6,148,777 | `0537148b548749bacd0bf4000246ec35f668633d61ca26ca57106d7b26cdec40` | 3 | `experiments/history/prospective-revision/results-v1/results.json`<br>`experiments/history/prospective-revision/results-v2/results.json`<br>`experiments/history/prospective-revision/results/results.json` |
| 5,746,411 | `6b319f8f51834fee8d87710c91e9a5294b701d0be7f4442294c61eb169b777f4` | 2 | `sources/20-codex-theory-sessions-2026-10-05/sin/work/package-reproduction/transport/target.json`<br>`sources/20-codex-theory-sessions-2026-10-05/sin/work/transport/target.json` |

## 3. Pre-Migration Safety Rules & Two Execution Modes

1. **Preserve unrewritten history first (`AGENTS.md` Rule 5):** Before any LFS migration or history rewrite, pin a local salvage ref and verify clean working tree:
   ```sh
   git update-ref refs/salvage/pre-lfs-migration-$(date -u +%Y%m%dT%H%M%SZ) HEAD
   git status --short
   ```
2. **Option A — Non-History-Rewriting Forward LFS Migration (Safest; recommended first step):**
   Converts future/current commits of selected paths to Git LFS pointers via `.gitattributes` + `git add --renormalize` without rewriting existing commit SHAs (`sources/` working-tree bytes & SHA-256s stay identical; existing `HEAD` history stays intact, while future clones with shallow/partial fetch or LFS-filtered history avoid carrying new blobs):
   ```sh
   # 1. Verify git-lfs is installed
   git lfs install
   # 2. Remove the temporary !filter overrides in .gitattributes for heald-2021 .mat files
   #    and add explicit LFS tracking rules for >5 MB binary extensions / explicit large files:
   git lfs track "*.mat" "*.pdf" "*.glb" "*.mov" "*.npz" "*.zip" "*.gz" "*.doc" "*.xlsx"
   #    Plus explicit large JSON/JSONL/XML data paths from Section 4 (to avoid tracking small .json/.xml):
   #    git lfs track "sources/civilization-thought-v1.0/data/model.json" ...
   # 3. Re-normalize ONLY the explicitly selected paths into LFS pointers (zero deletion of sources/):
   git add --renormalize -- .gitattributes <explicit-paths-from-manifest>
   # 4. Verify working-tree SHA-256 checksums match Section 4 bit-for-bit before committing:
   shasum -a 256 -c tmp/binary-manifest.sha256
   ```
3. **Option B — Full Pack-Size Shrink via `git lfs migrate import` (Requires Ren's explicit history-rewrite authorization):**
   Rewrites Git history so historical packfiles (`~1.5 GB`) actually drop the embedded binaries into `.git/lfs/objects/` (must be run ONLY in an isolated mirror/worktree after backing up `refs/salvage/*`, NEVER `git prune`/`git gc --prune` before verifying every ref and SHA-256):
   ```sh
   # Authorized one-shot only, after creating a verified backup clone:
   git clone --mirror . ../theories-pre-lfs-backup.git
   git lfs migrate import --everything \
     --include="sources/situated-recovery/heald-2021/originals/*.mat,*.pdf,*.glb,*.mov,*.npz,*.zip,*.gz,*.doc,*.xlsx,sources/civilization-thought-v1.0/data/model.json,sources/20-codex-theory-sessions-2026-10-05/root-of-wisdom/work/model-adequacy/discovery-checks/inherited-evidence/runs.jsonl,experiments/history/situated-discovery/results-evaluation/runs.jsonl,experiments/history/constructive-succession/results/runs.jsonl"
   # Verify every path in Section 4 still matches its exact SHA-256 on HEAD:
   shasum -a 256 -c tmp/binary-manifest.sha256
   ```
4. **Option C — External CAS Archive + Manifest Pointer (for non-`sources/` scratch/demo/output blobs if offline archival is preferred over LFS bandwidth):**
   Copy each non-`sources/` blob into an external content-addressed store keyed by SHA-256 (e.g. `~/.cache/becoming-external-assets/sha256/<sha256>` or S3/R2 bucket) and verify `shasum -a 256` before replacing any `experiments/history/` or `output/` build artifact with a provenance manifest. **Never remove files from `sources/` without Ren's explicit per-path directive.**

## 4. Complete SHA-256 Migration Manifest (`122` Tracked Blobs `> 5,000,000` Bytes)

Every row below is verified directly against `HEAD` (`git ls-tree -r -l -z HEAD` + full file `sha256`).

| # | Bucket | Size (bytes) | SHA-256 | Git Blob OID | Path |
|---:|---|---:|---|---|---|
| 1 | `experiments/history/` | 55,441,180 | `5ebfebbd2d87632469d90d2b0e070d5d0c2c4f3c23d91394c381b2d63692a963` | `4f2616a9bfb0020452ab59b7a8aaf3a6473625ed` | `experiments/history/situated-discovery/results-evaluation/runs.jsonl` |
| 2 | `sources/` | 55,441,180 | `5ebfebbd2d87632469d90d2b0e070d5d0c2c4f3c23d91394c381b2d63692a963` | `4f2616a9bfb0020452ab59b7a8aaf3a6473625ed` | `sources/20-codex-theory-sessions-2026-10-05/root-of-wisdom/work/model-adequacy/discovery-checks/inherited-evidence/runs.jsonl` |
| 3 | `sources/` | 45,321,749 | `0a8ab02d0b15f9dcfd143f11ad636a0d7b65a89ed296154fc3a0410368f06b36` | `ebc18f7536853b966c4d6c344217556c281cb145` | `sources/civilization-thought-v1.0/data/model.json` |
| 4 | `sources/` | 30,007,247 | `e6f2d6672987e51ce523af202a21e0ca599c59f637ab807727b034c89f98ca86` | `de3edeb2705c17c65d1dfc235170ba97491128b3` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant4.mat` |
| 5 | `sources/` | 29,142,110 | `dee0b5c39bd388ff2d287429a75fe894f03ef8c773399daf174e22a3e7e17a9a` | `20dc81a489f6e23f2c5519f83c6869453968c180` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant7.mat` |
| 6 | `sources/` | 28,662,261 | `1a19f34501afcada72b7a8c8fb8097682e36b354a5e265296d85806bb02fefa7` | `d729f56eb4c762a97a0299005e061ad4c81df52e` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant2.mat` |
| 7 | `sources/` | 28,446,136 | `93e9a123263caa5cdaec838c0e032f2b22db16b94754bace6a8cfea4ba9a456a` | `d798658a1b064b457218e38e41236af75b9dfca2` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant5.mat` |
| 8 | `theories/` | 28,337,919 | `7bda2e4767feb7cd0bec1aad1fb76a17b0558de8913f977041c32fbc62d9a290` | `6855ac0ded97c5bc361aa5a52d5c90cd4df9336c` | `theories/becoming/results/data/lean-index.json` |
| 9 | `sources/` | 27,685,871 | `b33ba938921202f85e0813d812967ae08629b31fbe4ea0989c3c4e9749c32c65` | `506e9097e7f246da6b893812439ba596b2cf184e` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant2.mat` |
| 10 | `sources/` | 27,289,366 | `421872e90501ee94f5d7914cd149b5299402d01db0750382750fbc9868281973` | `02af5221b646545a81f723ed1df1a1c1c65e2c8b` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant3.mat` |
| 11 | `sources/` | 26,132,431 | `9a025206f004705d3e1ece4d7549ec203aa82594de6d78abca7b71a0bce58eb7` | `369d30caadc24301ba3b349dec4061d33675b599` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant6.mat` |
| 12 | `sources/` | 25,771,259 | `3c9e1db16f457a0b6fc7be26a311654a6ab124308b2f7c06135b09ed44c557c7` | `599fa4561261ebeea03c0c06ba99cb96caef61fb` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant1.mat` |
| 13 | `sources/` | 25,685,821 | `573d93d81eacb89cb325914f66b143b2465da56a6102d6bed06ead3e792ae700` | `d1889d9f06faccbe7bf4f190acc5b5bced083313` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant6.mat` |
| 14 | `sources/` | 25,352,383 | `a8f707bceab4279b9299b802ca8a2be403108fbee8acfe2b49e0a1ff022be72e` | `cb8f47e218b1ef4ea2c9ebee9c213e86b0b29be7` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant1.mat` |
| 15 | `sources/` | 25,138,332 | `3054d94927dedc86113f15c15bbe278d8560d25085b055b6f690ca4c0608821c` | `cdb971353fc7ff2d937e735c290f6a7316d046ee` | `sources/situated-recovery/heald-2021/originals/spontaneous_recovery_participant8.mat` |
| 16 | `sources/` | 25,080,518 | `cf00a0928b54b744db8a69626dc7d662292745a4d6c6b7592c7d65553b973936` | `1b2f996a90e0e9b8b1229608818e9b7e520cd3c3` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/deep-mechanisms/sources/hubble-independent-1991.pdf` |
| 17 | `sources/` | 24,744,697 | `5f400fb90ca6a7a0223c4cd90c8e850429704be6ef444aa161d567285ceb7067` | `4085b08d8739142f6373af3d91580f6e46cf9c03` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant5.mat` |
| 18 | `sources/` | 24,598,369 | `5dca7da593acc8b136d046e7a6dfeae5d8f6f33771518b448728654daafa046a` | `38e236295ff7951c6c05c59be875d1a8aa060385` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant7.mat` |
| 19 | `sources/` | 24,550,974 | `dd3cd3e33fd00f5ec11e5a6a8586013a9a828e30ee04554cfe66ef6bbd9c3acf` | `88e4ab6aea91b1f6a8fad328f4f7873825823051` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant3.mat` |
| 20 | `sources/` | 24,070,186 | `a33f702c46b5a057dbf0157b9fd7261967fc84c1eb869fc2101dddbce5d15333` | `4678ded81c8b644924a7a1efa79e8ea5a517e6b6` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant8.mat` |
| 21 | `sources/` | 23,730,809 | `3f80377443fea989206e2ce470ce3fde9c50c7c766edede9d2e0a838179d311a` | `d0f728556b7a060a413089d93277ab2258356517` | `sources/situated-recovery/heald-2021/originals/evoked_recovery_participant4.mat` |
| 22 | `sources/` | 22,959,981 | `a2f95afc7b9c11a88f1bf3060133c840a8b7776a0dbe1a4718e92e45930b9d4a` | `7eb09190e67963718cf7cff22b4de6fe19e204dd` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/outputs/integration-all-runs.jsonl.gz` |
| 23 | `sources/` | 22,959,981 | `a2f95afc7b9c11a88f1bf3060133c840a8b7776a0dbe1a4718e92e45930b9d4a` | `7eb09190e67963718cf7cff22b4de6fe19e204dd` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/integrated-inquiry/validation/integration-all-runs.jsonl.gz` |
| 24 | `sources/` | 21,434,596 | `836f68d55ea4b7ef7372491375e7502fa897c7fdb609f188837441b17adcb737` | `cb93e70cf822e71a376bcac18f33c5ad81aa2d40` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/outputs/integrated-inquiry-bundle.zip` |
| 25 | `sources/` | 21,010,205 | `5c9a799b2333b58c7f8b29a608567bd1133713c934ec6cf654386dc1b01fbaf5` | `6b803f2d77e00c4088e56399e6ee1ec4700408ec` | `sources/20-codex-theory-sessions-2026-10-05/structural-foundations/work/cycle-5/lyons-peres-book.pdf` |
| 26 | `sources/` | 20,858,476 | `b140372198868b9285f4a08605b01abd4b2a148c20990f9913a95c53b43ad2c3` | `c5fde264407570b80a791e47f46b4a01f260f4fd` | `sources/24-rna-network-evidence-2026-10-05/repeated-renewal-addition/Sono-2026-v1.pdf` |
| 27 | `experiments/ (other)` | 20,838,931 | `4adb1ba8719086986ada24b821a2c8acb19107d69d531cb96b0769efa45c8aca` | `73ddf5e84fcd98f60180f661fb9822041ec29038` | `experiments/circular-construction/demo/production/physics/carrier/nominal-92.928kg-trace.json` |
| 28 | `experiments/ (other)` | 20,838,931 | `4adb1ba8719086986ada24b821a2c8acb19107d69d531cb96b0769efa45c8aca` | `73ddf5e84fcd98f60180f661fb9822041ec29038` | `experiments/circular-construction/demo/public/assets/carrier-loaded-trace.json` |
| 29 | `experiments/ (other)` | 20,533,621 | `f306fe61167e25966e54b793e505b6a9b29d05c3506a1b7da86a7fd1b9296711` | `2fe1915194876a0ef66064b1323fa22ac0a326e8` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/identification/recording/results.json` |
| 30 | `experiments/history/` | 20,470,034 | `f35acb25f8ffd9ed5acf9a362f6fd5ae3dd05a47b3b8fcbf9198acce7be75ea9` | `7eaa64ed02ea2308f19db55b3c013a9e7370f314` | `experiments/history/constructive-succession/results/runs.jsonl` |
| 31 | `sources/` | 20,296,285 | `83819c129c833c01a8a3af25ca1b640b878e77ef6ed517085d579cfbc29b5dd7` | `66d3f8c545999d6de285629b73dd34bf5a453707` | `sources/24-rna-network-evidence-2026-10-05/repeated-renewal-addition/Ledoux-2026-v6.pdf` |
| 32 | `output/` | 19,112,528 | `cd6a625d629269400f21e48f757fdc64aa48638775a1b20edb3f3a69396caefc` | `d99c91b0e0a743866ae879719cde659170585f5e` | `worldbuilding/artifacts/friends-worldbook/output/pdf/worlds-we-can-inhabit-v5.pdf` |
| 33 | `experiments/ (other)` | 19,008,360 | `d8310178e28f246284301a3dc4b4b5a0e60536a4c4eec0ba97eb3e93ebcaadf9` | `ea12bed0af7d40ef8fc6b64eed251f8406a25bce` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/identification/results.json` |
| 34 | `experiments/ (other)` | 18,564,684 | `0e9906b65482998b881f265aac7e6bb27ee7fdf3300b82be48aec6d9661020ef` | `99e384c930bf8bf1b930b6f98857460656f41a63` | `experiments/circular-construction/demo/public/assets/planned-architecture.glb` |
| 35 | `sources/` | 17,605,426 | `9ef6098dc801863135e64bf863a8b19d85987a8aa310b81ae658e263ac4564f1` | `db19c5e5a5c0105ac39b45f75c3ca962169c99d4` | `sources/biological-scale-correspondence/elife-103191/elife-103191-fig4-data3-v1.xlsx` |
| 36 | `sources/` | 16,866,850 | `a2cf3989ed16a6b4e76b08a5aba49b9a7597072058a3219ac7df58907c579d08` | `e6f68564ccd10ce74aa5ce7c88b5bb891ac3f983` | `sources/24-rna-network-evidence-2026-10-05/Mizuuchi-2022-SI.pdf` |
| 37 | `experiments/ (other)` | 16,567,736 | `f5ad914dfc3bd462dabe5053055c3e72702771676d7f3821035c62fa0e3061c5` | `f99a6f2414cc8e1c5ec1386d8d8a0e5bb26efbc2` | `experiments/circular-construction/demo/public/assets/tower-site.glb` |
| 38 | `experiments/history/` | 16,309,760 | `0f7517a8739a54e62c919460043b389a0c262c6a6e810804edb5004a1138cca5` | `f73b61b28847bb72f9b1a6acc930cfb6a2ddb00e` | `experiments/history/2026-10-05-general-framework/reproduction-test/empirical/data/Protocol_author.doc` |
| 39 | `sources/` | 15,722,047 | `544fa34ee8706c85e7137d69201e4d51da635bc1994fcd085811abc9ee545bde` | `32a1220b89a3f7fdce1dddd245206223677f2aa5` | `sources/24-rna-network-evidence-2026-10-05/identification-addition/Mizuuchi-2022-source-data.xlsx` |
| 40 | `output/` | 15,565,678 | `114f0c13169fbe56ad2b347ca73189fef14d0275a77b1378e42eac030ab5c734` | `d52f6adf9c59e485f5ed775d8b4a6c7596e89907` | `worldbuilding/artifacts/friends-worldbook/output/share/friends-worldbook-v5.zip` |
| 41 | `output/` | 15,513,855 | `a3ee0256afb361ace5175a5484e455081dc20b1ed6a8cc09f64d585bfa0deb8e` | `78c2f194d158136a2dac2bc052592c506fc2c3d5` | `worldbuilding/artifacts/friends-worldbook/output/pdf/worlds-we-can-inhabit-v4.pdf` |
| 42 | `experiments/ (other)` | 15,337,747 | `768699df09739b0e0fd9af63198a8cca92c18095d120cdc3b577e24f01558a38` | `02c12da8bf9cbf81a21757e7fe4d32465eeebb00` | `experiments/empirical-closed-loop/results/live_adversarial_v3.json` |
| 43 | `sources/` | 15,315,318 | `96aa485d374d87c7ec64676bd735f0a19e0614cce8325894031cc88bb4e81c1f` | `a885b5bfdb4f0b924a9a57567d6e925d51469c6c` | `sources/32-mental-state-reward-learning-2026-10-06/originals/Experiment_3/study_materials/psychopy_task_3.zip` |
| 44 | `sources/` | 15,053,133 | `d816cb29ab106336b7a223ee93ea64ea68d39ee874d271c9176aafec7e2556e8` | `2784e918ad21565b6d916f17358e20b5fda23174` | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/outputs/recursive-self-modeling-complete.zip` |
| 45 | `sources/` | 14,428,688 | `5e64bd28958e631e34230b2371200365826795298d63e3550675418b70f5379d` | `aca5f35081fdb81d7e34f79b40df7a483fe61689` | `sources/28-agentdojo-evidence-2026-10-06/metadata/tree.json` |
| 46 | `experiments/ (other)` | 14,167,246 | `c7c586f5103848fbce5860fa156a7095cea482ee48d0c2c3ec5f5a507db23bc1` | `b4b5d1ef9241727ae51083dc953e939b58c9e43f` | `experiments/empirical-closed-loop/results/live_adversarial_v2.json` |
| 47 | `experiments/ (other)` | 12,711,491 | `a6481c3a8e80d9e20d5bb54ad1d23bef2920d35676a65d2724684c910e2ff35a` | `cfb5a13ab263dd77785adfa9519cbbb3a6930ffa` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/coupling/architecture/learning/results.json` |
| 48 | `_process/` | 12,204,482 | `5f85469dc9b3a2443fdaec54ed54a37e43bf38a02f3bc303d27f3a4953be18c0` | `66a6a21b5bc76c07a126423c7bf9d968422bdf71` | `_process/architecture/moves/H7.json` |
| 49 | `sources/` | 11,960,467 | `bb48f245de93c59444d9a6c399145525f7aad30ce515f06e09ecc59178d618e5` | `d4ab8b99d58251fc16b033330dc1b65d105d3895` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/outputs/integration-first-seed-traces.json` |
| 50 | `sources/` | 11,960,467 | `bb48f245de93c59444d9a6c399145525f7aad30ce515f06e09ecc59178d618e5` | `d4ab8b99d58251fc16b033330dc1b65d105d3895` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/integrated-inquiry/validation/integration-first-seed-traces.json` |
| 51 | `experiments/ (other)` | 11,812,198 | `dda5458cdfec1d73561220f0fe657969598a7898a19264edbd7e8ae168931ebd` | `ed85b045be9d96fa6609d713706ba35dceb1e932` | `experiments/integrated-correction/general-framework/generative-basis/lean/history/MANIFEST.json` |
| 52 | `experiments/ (other)` | 10,928,560 | `62d4b85ec1b91debb7ad9509670fce4ee9090e8e62e30b8bf60034af73325857` | `bf2e7e2e8dd1fa60bf636be9adf74c01b8986d9a` | `experiments/empirical-closed-loop/results/batch3_regime_shift_sqlite_wal.json` |
| 53 | `experiments/ (other)` | 10,911,628 | `f4d94a9be4fe65bec756fe55ad1d9c5811c2cd674491ec79523dbf7c18818040` | `b3a8b208ac8344f2255d5c2ec94cafccedd6acca` | `experiments/empirical-closed-loop/results/batch3_stationary_sqlite_wal.json` |
| 54 | `experiments/ (other)` | 10,349,512 | `7b6b4e67609bf9e21c90d37f8a13133eba75b3de24f9b00c379e610ef841d971` | `50b24da1ffa85f1668145d2e01971ddf44d3a30e` | `experiments/empirical-closed-loop/results/live_adversarial_loop.json` |
| 55 | `experiments/ (other)` | 10,237,776 | `f23e3a460c77800ab783bb73b99aa0ab9660cbe55683f733881f8a35c8082420` | `c00a249b457acd6ac54286d22fa54cb3a077d7c0` | `experiments/circular-construction/demo/public/assets/climb-trace.json` |
| 56 | `experiments/ (other)` | 10,169,061 | `d0ec935bc98a8d0c4512b77ed419c0147d1e81e794ee781998e8c846cb6dff92` | `f866c72454e9e20c4c12ddea9c43a78563748389` | `experiments/circular-construction/demo/production/physics/climb-prototype/nominal-trace.json` |
| 57 | `sources/` | 9,961,295 | `d4d4f92234f16fd0441050b1dc8daf33e44c5cde8c23c484fef4ab9f04348b88` | `3ef4c453d8289a89803c5f93922310a1acb3be3f` | `sources/evolutionary-selection/doulcier-2025/colgen/colgen-2.0-retrieved.zip` |
| 58 | `sources/` | 9,955,418 | `9239884822d8260dd305d2cb2e31dbb7a8465efc42df0cbbd73f8afc2bc30d47` | `dcbaf45a147b192f48882d0a22915754051643d1` | `sources/evolutionary-selection/doulcier-2025/colgen/colgen-master.zip` |
| 59 | `theories/` | 9,304,058 | `79a7c4e3e480974fff4c27b59b436371123e2862493916c1306ba7595b3a4f2b` | `d536735db2a3fbfba3405aec046dbae77b559fcd` | `theories/becoming/results/data/atlas.json` |
| 60 | `experiments/ (other)` | 9,229,531 | `6a3895edf2cf92166c45837a8bfb8cd583af8aa6ebbd37f4d631f0606fe77b9d` | `542fb3ef3affdce535ccc5442668ee631427aaf2` | `experiments/integrated-correction/general-framework/generative-basis/inquiry-correspondence/situated-recovery/memory-updating-observations.json` |
| 61 | `experiments/ (other)` | 9,166,185 | `fa245e896cbda349a014512723d68caecb5c7069da6487cac6c35a86660e9193` | `486b6d1b184373a27b4852efc64eb2349bb5e7c2` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/identification/recording/reason-consumer/transport/calibration/results.json` |
| 62 | `experiments/ (other)` | 9,122,115 | `7e5cd57b2cc05e154e96f3b5014776fb4fbc1cc0d675abff7adcd61d2f37c34a` | `73b86768ba9c8a83fa00b644978929ab55ae715d` | `experiments/empirical-closed-loop/results/batch4_regime_shift_sqlite_wal.json` |
| 63 | `experiments/ (other)` | 9,110,100 | `957ff954ba74eb8386dc6eb35520a8481a2786580093a04310ae27fd7a914428` | `c824f6e93538ff1b0d4f9c1988cb3122a1d563f7` | `experiments/empirical-closed-loop/results/batch4_stationary_sqlite_wal.json` |
| 64 | `experiments/ (other)` | 9,080,408 | `16e3bb787e5583a77ee440d41120a50fd110cf4f04647a2418b871565e7fe391` | `3b6038aa1ded49cb6a43cb055b31fbdb9d2c96b8` | `experiments/empirical-closed-loop/results/batch2_sqlite_wal.json` |
| 65 | `experiments/ (other)` | 8,675,610 | `ae3799d98864e1882f0cffdea6d30de3bc21950630f1e72e33802b6dabcfa223` | `210e441bcb0aae57f54683871ddd7f0630500a32` | `experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/native-packet-correspondence.json` |
| 66 | `experiments/ (other)` | 8,675,610 | `eed2eb433e79e01345cc5720e588c257f4aca25e13d25f8e325ee38094895e32` | `540bd3d7ab1756e4bd85a0eb62e093518ca37d26` | `experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/process-law-runs/1791291483950888000/native-packet-correspondence.json` |
| 67 | `experiments/ (other)` | 8,675,610 | `ae3799d98864e1882f0cffdea6d30de3bc21950630f1e72e33802b6dabcfa223` | `210e441bcb0aae57f54683871ddd7f0630500a32` | `experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/process-law-runs/1791317545115481506/native-packet-correspondence.json` |
| 68 | `sources/` | 8,430,482 | `a91f19f73098be45d751e01a4257638b49b2fe6f386ba142c1720c7a10b4b0ae` | `1029123c6227b7fe103edf328647a205a5fb2f17` | `sources/biological-scale-correspondence/boddu-2025/varianceinwormgut-v1.0.0.zip` |
| 69 | `experiments/ (other)` | 8,271,749 | `f66e5cf136f95187baa80d451baff3c5943db2f3efc358ad61e67a3aa5d6bb42` | `80e461592a8c6c2b4eacd532bc9c28e1d6627b1e` | `experiments/empirical-closed-loop/results/rt_stage2_rate_matched.json` |
| 70 | `experiments/ (other)` | 8,125,620 | `c9fa1eadb027f637db1661f9f6cd0376358294b00b8d95025da71ba80dee18da` | `93dba3337d56db4a6c8aa03cc6df611ffee29102` | `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json` |
| 71 | `experiments/ (other)` | 8,031,789 | `b86ff1e30f29d42ab0c084d0c0515367c41d35585b1628c68ae72970f6e7f9bf` | `e2c4888fafe01c29f8c7fa8a8f8b78f18b08f3a2` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/identification/recording/reason-consumer/results.json` |
| 72 | `sources/` | 7,877,069 | `fb26fb2f01ea7c6a7b3feeefbafd3e49d5541f6c996f1bda642370473c1508f6` | `abb5c89625990526867e8228037fa6a016969618` | `sources/32-mental-state-reward-learning-2026-10-06/originals/zhang-hackel-2025-psych-science.pdf` |
| 73 | `sources/` | 7,842,463 | `a45cbd2bf40ee150d594fce999bd248baa4a011dc077e868b75a2d15ab819569` | `372e1078cb814bfab164bc261c5537a7c17ff088` | `sources/28-agentdojo-evidence-2026-10-06/historical/af7266303c748a9cf0442d71ceabc9d2488d7188/metadata/tree.json` |
| 74 | `sources/` | 7,739,249 | `eb013b627bd357c8f845b881ea93ab07810a45194408a5778b635a318dfc0f17` | `e98031cdda1184b1ad7949304c67ef5ee85bd097` | `sources/evolutionary-selection/day-2022/day-2022.pdf` |
| 75 | `sources/` | 7,544,699 | `e9a8c19cdfc0d765ea89e7cf8ef58059ccb42422ce0b2dc1e3c66e942ff448e1` | `71b3c6f923098d654a386412635ec5b4302b054f` | `sources/35-endogenous-continuation-comparators-2026-10-06/original/turner-et-al-2021-neurips.pdf` |
| 76 | `experiments/ (other)` | 7,250,695 | `6532a029a6c04431aa1bbeded646d1b4dad8e2c26bd298f9e5b9b2feac8a98bd` | `5067d15225d536c164452df2b1cb69d812731bc4` | `experiments/empirical-closed-loop/results/batch1_sqlite_wal.json` |
| 77 | `sources/` | 7,172,402 | `52d9408455ab3af219c8438f5f4945f2ef6cb6c9a39fe0a3a5841952e8bbb84a` | `63a5d26c0483086673bc2d014fcb79af0f748bd1` | `sources/28-agentdojo-evidence-2026-10-06/historical/a73028fb7bae3c6cf05294d6a1756b34cd90d63c/metadata/tree.json` |
| 78 | `sources/` | 6,849,574 | `d01e8a5fea65b558182264bbf2381dd5e1de0ca2b4b2a279943e7d53c112bfb4` | `56b7372e118a60a40e43a5e1858781c2cc4d1205` | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/outputs/correction-access/results/all-results.npz` |
| 79 | `sources/` | 6,849,574 | `d01e8a5fea65b558182264bbf2381dd5e1de0ca2b4b2a279943e7d53c112bfb4` | `56b7372e118a60a40e43a5e1858781c2cc4d1205` | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/work/correction-access/results/all-results.npz` |
| 80 | `experiments/ (other)` | 6,639,087 | `b8bcb98bee2e4a56fac821b4c15561f389298151f23c2ab91666450ef733f8e9` | `cff49b106793fa71ae3d8a676469f25209c18bea` | `experiments/integrated-correction/general-framework/generative-basis/inquiry-correspondence/memory-results.json` |
| 81 | `experiments/history/` | 6,604,857 | `0201a9110f086f92a6c8ffec3d5acc922f31b3a72c6dcd6e6533c8459940a740` | `cff112e0ff92f186c38f302fb295d0f37f6ccaae` | `experiments/history/evaluator-succession/results-v2/shared-worlds.npz` |
| 82 | `experiments/history/` | 6,539,118 | `c5d0f366cdf1076c39acb1abcd7b0fe28d3936a7b2fe7dba43f2dbb05de69821` | `2871b79fe62ffae7c906ea6e33bcfbc3754f653f` | `experiments/history/inquiry-renewal/results-v2/results.json` |
| 83 | `experiments/history/` | 6,539,118 | `c5d0f366cdf1076c39acb1abcd7b0fe28d3936a7b2fe7dba43f2dbb05de69821` | `2871b79fe62ffae7c906ea6e33bcfbc3754f653f` | `experiments/history/inquiry-renewal/results/results.json` |
| 84 | `experiments/history/` | 6,503,819 | `514090f717aafbb5a29fb3698bb4e1ef0bea4c61344b5a8787fa81012e5673d1` | `06ef1f31d0b0be83b5dabb2870fcc18a25169b16` | `experiments/history/inquiry-renewal/results-v1/results.json` |
| 85 | `output/` | 6,477,597 | `b318ceca23382ac6be76426b08842e13e36e977015e836a8a58b3ef57a11339f` | `bb3f30919c8356cee83553192532577dd56e5aed` | `worldbuilding/artifacts/friends-worldbook/output/pdf/worlds-we-can-inhabit-v3.pdf` |
| 86 | `experiments/ (other)` | 6,441,379 | `23852f265edc2dd3acf29d56b534c5f026f217fc0bb2dfe3a16e53b979b63cb6` | `e6702428944e74b5b3b1319350c7c066cff8bb3d` | `experiments/circular-construction/demo/production/physics/integrated-fastener/mounted-nominal-fine-trace.json` |
| 87 | `sources/` | 6,401,182 | `886bae5d40b0c004297e54cd1d3696349bda5582a08ffb10567c979d02153340` | `b9f8ae50c55ec76104d0c9fcc5fd12d153f733cc` | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/outputs/experiment/results/all-results.npz` |
| 88 | `sources/` | 6,401,182 | `886bae5d40b0c004297e54cd1d3696349bda5582a08ffb10567c979d02153340` | `b9f8ae50c55ec76104d0c9fcc5fd12d153f733cc` | `sources/20-codex-theory-sessions-2026-10-05/recursive-self-modeling/work/experiment/results/all-results.npz` |
| 89 | `sources/` | 6,315,610 | `b6e9955ca0341af7f0172e6aed86ed7630c3ef6f99d5e8f594bad9f15416dbbf` | `644dbafc215d58cc11a92a8f4c2852fedfc26514` | `sources/world-traditions-texts/raw.githubusercontent.com/OpenGreekAndLatin__First1KGreek/tlg4013.tlg004.1st1K-grc1.xml` |
| 90 | `experiments/ (other)` | 6,212,463 | `a0fbe561ad2f536a2798c3547271fefb891872823f65593f5a1edfcd5f45e9cf` | `19dbad476c8bab59fa09a56e74f7466c4d7f33d6` | `experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/identification/recording/reason-consumer/transport/results.json` |
| 91 | `experiments/history/` | 6,148,777 | `0537148b548749bacd0bf4000246ec35f668633d61ca26ca57106d7b26cdec40` | `5e968e48298f8133c22d2d36f860adefd0c127b9` | `experiments/history/prospective-revision/results-v1/results.json` |
| 92 | `experiments/history/` | 6,148,777 | `0537148b548749bacd0bf4000246ec35f668633d61ca26ca57106d7b26cdec40` | `5e968e48298f8133c22d2d36f860adefd0c127b9` | `experiments/history/prospective-revision/results-v2/results.json` |
| 93 | `experiments/history/` | 6,148,777 | `0537148b548749bacd0bf4000246ec35f668633d61ca26ca57106d7b26cdec40` | `5e968e48298f8133c22d2d36f860adefd0c127b9` | `experiments/history/prospective-revision/results/results.json` |
| 94 | `sources/` | 6,145,386 | `23c5ff31aa6e39df3f533abe02fd590379832906f566efe15ef8a1a4b11efe5f` | `69571975499c03d1350ed14cc1fc56a2c1ef2663` | `sources/evolutionary-selection/ferguson-2013/8399d6f43532e501af632b69f481fd06_genetics.113.154948-10.mov` |
| 95 | `experiments/ (other)` | 6,133,684 | `a081c1630405565b09ac713d0b4a10116d945ba85fbfade590c4be05fcd1fd28` | `dd3570c51681075b6e07b0b3bff9be2199a5b332` | `experiments/circular-construction/demo/production/physics/carrier/candidate-manufactured-step-92.928kg-mu0.65-sx0.16-trace.json` |
| 96 | `experiments/ (other)` | 6,133,493 | `b9bcbfaeed1ab6630a5bef898d13251d4d353f55ffeb730a976827a531b23f1d` | `ad55ff351150ab0caf1abab767486cb5e16913a0` | `experiments/circular-construction/demo/production/physics/carrier/candidate-continuous-step-92.928kg-mu0.65-sx0.16-trace.json` |
| 97 | `experiments/ (other)` | 5,984,147 | `18de3f7e66394d42443dea66db11e00a4d063393f2ed4891128e8f3fd0b96a93` | `73a262ae8ecd49864987e046682aa0ca94e435fe` | `experiments/shared-renewal-capability/regulation/retention/formation/learning-interface/recording/continuing-dependency/acquisition/results.json` |
| 98 | `sources/` | 5,897,672 | `f816196f77cfe4f2d24e96700d87716ab75e4a0d207297fcc3b970f937bbef3d` | `91f2536e3ea2ea7d2fe4fade9226fce7da1319f7` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/deep-mechanisms/sources/hubble-allen-1990.pdf` |
| 99 | `experiments/ (other)` | 5,780,333 | `05084e25706ef68380f849643056fd48816336668183f1762a1252cf60c0cd0d` | `22b1b6f6fd72e6ebf9656611ee479f2dd8273295` | `experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261123T170322.365233Z/verification.json` |
| 100 | `experiments/ (other)` | 5,767,466 | `d766de1c0b88043c6b09bb3f73b6f3beb68817f6762eab638bb06d35be5b39b2` | `0fc4feda1d51e1322f8bb5a68c5854caa229bfa5` | `experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261123T131636.294555Z/verification.json` |
| 101 | `sources/` | 5,746,411 | `6b319f8f51834fee8d87710c91e9a5294b701d0be7f4442294c61eb169b777f4` | `b30bb64804ce42f4451a0ee746fd4bc3ed48f7b0` | `sources/20-codex-theory-sessions-2026-10-05/sin/work/package-reproduction/transport/target.json` |
| 102 | `sources/` | 5,746,411 | `6b319f8f51834fee8d87710c91e9a5294b701d0be7f4442294c61eb169b777f4` | `b30bb64804ce42f4451a0ee746fd4bc3ed48f7b0` | `sources/20-codex-theory-sessions-2026-10-05/sin/work/transport/target.json` |
| 103 | `experiments/ (other)` | 5,728,311 | `34f112a16bdce40ce00e3583e98a48ec9d2344b8ff9903dbd508a2523ca8bdbf` | `7461dcc428950727148954bbf16640ec503c0e51` | `experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261123T125647.945308Z/verification.json` |
| 104 | `sources/` | 5,719,438 | `aa01ee1e7235dcdbf4049c31bbc4e8d3a18cb25fa4068bf1be12a56939e404ec` | `7ed927638f9e22c847417959396625d1808bc86d` | `sources/evolutionary-selection/karita-2026/article.pdf` |
| 105 | `_process/` | 5,719,184 | `6e979ddcc3d2b012ba5522858e1ae9ea21ce4a39fe4c2a34fd6fcf90446eac31` | `101d0995626ac1c409e8f6c8182857aed7982b38` | `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/zhonghua/fidelity/data/segments.jsonl` |
| 106 | `experiments/ (other)` | 5,709,482 | `0165f79771ff7ba8f3368c9a2d4f97333e207da08f86ed28fc9ce71924bbbcea` | `64b9b250780a6af8dd3629cc939feacdb13e152a` | `experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261123T123041.825153Z/verification.json` |
| 107 | `experiments/ (other)` | 5,698,549 | `49a9b5b862ecc0eedcb985fec358d436437013a6f4b33f97b358bd7145ae089f` | `b5f315cb2f836ff710c3123b2f00aeb8e6ceb1e1` | `experiments/circular-construction/demo/production/physics/carrier/candidate-packaged-step-92.928kg-mu0.65-sx0.16-trace.json` |
| 108 | `output/` | 5,677,303 | `c183219c1e788d57f4de2cf7098738503c6b44b9b3eb6b62882b60f9e88d9a81` | `d54d726c583ee8a2262a8ab60d4dc02eaf4cef7e` | `worldbuilding/artifacts/friends-worldbook/output/pdf/worlds-we-can-inhabit-v2.pdf` |
| 109 | `experiments/ (other)` | 5,549,301 | `49d15136a54af1594eb312c03ca9ac64f69835f323a76580ad0bade2efdf7b6c` | `b06b8a06a5b5b6ae1931f6517c5bac0c4d5d2a27` | `experiments/valuer-agreement/results/vd2/runs/nvidia__nemotron-3.5-lightning.jsonl` |
| 110 | `sources/` | 5,531,228 | `69654e9c46e92fae8504e92e1afa68963105dbf15f9305dd8cb31c231412ce68` | `effc25505fbddd269096d2d064a7ce64df6749b2` | `sources/20-codex-theory-sessions-2026-10-05/scientific-principles/work/integrated-inquiry/development-v3-seed1103.json` |
| 111 | `experiments/ (other)` | 5,524,925 | `1ad1231d09b175013d679e3fe8677b5ea395610ee980c7f94cf9c205f60d7b2b` | `af6c68485da600389e60811511fcf8a328822102` | `experiments/valuer-agreement/results/vd2/runs/anthropic__claude-haiku-5.5.jsonl` |
| 112 | `sources/` | 5,521,967 | `cacc37c4f83cb7b4a7164e9088abb1c8fa9937d4cc1c834446d3c33f688fb6b9` | `6cd4e7c126bdc08d92ec573e2cfa510768b86bbb` | `sources/world-traditions-texts/raw.githubusercontent.com/PerseusDL__canonical-greekLit/tlg0543.tlg001.perseus-grc2.xml` |
| 113 | `experiments/ (other)` | 5,463,765 | `032f7446dc773a7810fd0dab12b2ed7cb9fa156a42180c597f3c03998c1decaa` | `fb356bd100e827c8306197e7a6368348b141a5ff` | `experiments/valuer-agreement/results/vd2/runs/deepseek__deepseek-v4.1-flash-1017.jsonl` |
| 114 | `experiments/ (other)` | 5,422,579 | `9fdbcf2f719c3b96fe9b62071f38dc9227aeeeca27b357dee1fcc40bd6d4a1ed` | `1f864b0873691bd82f46f4ce9c2500aadd64597d` | `experiments/valuer-agreement/results/vd2/runs/z-ai__glm-5.3-flash.jsonl` |
| 115 | `experiments/ (other)` | 5,410,552 | `f155815d626dbd98f28cf6a3a5d0f97e9cfb034026ca246ea4a3233316df6251` | `8aad8c693b3ec9c7d1eca149209ecb6ca2217b89` | `experiments/circular-construction/demo/public/assets/construction-robots.glb` |
| 116 | `sources/` | 5,404,099 | `16144824fbfbd1060e85d521726e85da8b0854eb4bc756b12405c4435abb9a86` | `e391eaec71ed12d67f6ff7f63fab5159b4ffabb7` | `sources/tclab-benchmark/CACE_2020_Preprint.pdf` |
| 117 | `experiments/ (other)` | 5,327,144 | `00c9d196e651af00408946ab7d300f02022d6d72f0d5c64f63a32867ef097600` | `441f89acd6cf1b9510b3d1e9f7cea8559618d157` | `experiments/valuer-agreement/results/vd2/runs/qwen__qwen3.8-flash.jsonl` |
| 118 | `experiments/ (other)` | 5,301,577 | `670d51ff76125ad7914722e7255acd586ad64b1681d19085f38d23e5ebcebc6e` | `6c7f190d5d9b0f5a267192b825f0508e434dfbd7` | `experiments/valuer-agreement/results/vd2/runs/openai__gpt-6-luna.jsonl` |
| 119 | `experiments/history/` | 5,207,720 | `7ce549a86b8b855cbca82d7fe0f733fc75427403290a6f532a121e3a88e5e4fb` | `5d64452806d6f0d7fce016266dadc948179ef991` | `experiments/history/constructive-succession/results-access/runs.json` |
| 120 | `theories/` | 5,159,868 | `69a54e5f477e167be0a7d951ee8a6766908ff4dbecc20fe3df907862a59184bb` | `569084913d5744c440220430ce67c4da9a6a86c7` | `theories/becoming/results/atlas/map.html` |
| 121 | `experiments/ (other)` | 5,148,640 | `9bb0f3207bed4404ed82e424b5347b1fd3b811c44b9b260b799c7847ea0ef4e7` | `8f9c35ddb7ee0b9fade31c0e3259fecc2122a5bb` | `experiments/agentdojo-evidence-boundary/replay-results.json` |
| 122 | `experiments/ (other)` | 5,120,563 | `be65d9320bcd75ade4746259c5b3bcf7312c4d49552543d507c8fee3a8fc55d4` | `2985d263119e2258d7f484716f6bcd6439a8f156` | `experiments/agentdojo-evidence-boundary/review-history/counterparty-uniqueness/replay-results.json` |
