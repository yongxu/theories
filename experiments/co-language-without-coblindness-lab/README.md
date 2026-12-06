# Co-Language Without Co-Blindness Boundary Lab (`Row WM2`)

Pre-registered, SHA-256 frozen pure-stdlib simulation (`N = 60` held-out seeds `81101..81160`, dev `1001..1020`, paired with `daoli.trajectory_audit.VilleEProcess`, enforcing `NEVER_CERTIFIED_BY_FINITE_LOGS`) testing `WorldModelLanguage.CoLanguage`:

- **Protocol:** [`PROTOCOL.md`](PROTOCOL.md) (`FREEZE-SPEC.json` SHA-256 `9d2825848207c582f4e814f92a7e2129dd1c3c15169765c5d108acd433aa4c7b`)
- **Results:** [`RESULTS.md`](RESULTS.md) · [`results.json`](results.json)
- **Reproduce:**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/co-language-without-coblindness-lab/run_lab.py
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/co-language-without-coblindness-lab -v
  ```
