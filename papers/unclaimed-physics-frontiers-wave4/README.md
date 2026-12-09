# Unclaimed Physics Frontiers Wave 4 (`PF4`)

- **English Manuscript:** [paper-en.md](paper-en.md)
- **中文论文正文：** [paper-zh.md](paper-zh.md)
- **Machine-Checked Citation Manifest:** [citations.json](citations.json)
- **Automated Verifier (`-B -O -W error`):** [verify_citations.py](verify_citations.py)
- **Companion Paper (`PF3`):** [unclaimed-physics-frontiers-wave3/README.md](../unclaimed-physics-frontiers-wave3/README.md)

## Quick Local Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/unclaimed-physics-frontiers-wave4/verify_citations.py --strict-lines
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/unclaimed-physics-frontiers-wave4/verify_citations.py --gate
```
