# `EV19` Stage 3 — Public Dataset Audit (`Sanchez & Gore 2013`, Honest Block Recorded)

[README](README.md) · [Stage 1 Selection](SCOUT-AND-SELECTION.md) · [Stage 2 Freeze](PROTOCOL-FREEZE.md) · [JSON Audit Receipt](receipts/ev19_stage3_data_audit.json)

> **Status (`stage3_no_raw_numeric_table_in_plos_si`):**
> Following confirmation that `CONV1` landed `FREEZE-SPEC.json` (SHA-256 `59e11967c35b155b0c1ba72778be086feb6ee95742dc441c4c8a5ef3e8b3f148`) on `main @ ed951db0db73` and Ren's explicit Stage 3 download authorization, all 6 public CC-BY supplementary files from **Sanchez & Gore (2013)** (*PLOS Biology* `10.1371/journal.pbio.1001547`) were downloaded outside the repository (`/tmp/ev19-sanchez-gore-2013/`) and checksum-audited. **Zero machine-readable raw trajectory tables (`CSV`/`XLS`/`TSV`) exist in the PLOS SI or article XML** (`s001–s005` are PostScript `.eps` figures; `s006` is a Word `.docx` mathematical text appendix). Per Rule 2, we **refuse to eyeball, digitize-by-guess, or fabricate numbers from `.eps` figure plots**.

---

## Downloaded Artifact Audit Table

| File ID | Content Description | MIME Type | Bytes | SHA-256 | Raw Data Table? |
|---|---|---|---:|---|---|
| `plos_article.html` | PLOS Biology article page | `text/html` | `225,515` | — | No |
| `manuscript.xml` | PLOS JATS XML full text & SI catalog | `application/xml` | `95,157` | — | No (no Dryad/Zenodo deposit) |
| `pbio.1001547.s001` | Figure S1 (`.eps`) | `application/postscript` | `1,176,113` | `0e92cf97cd5e...` | No (PostScript plot) |
| `pbio.1001547.s002` | Figure S2 (`.eps`) | `application/postscript` | `467,036` | `50601e8bda44...` | No (PostScript plot) |
| `pbio.1001547.s003` | Figure S3 (`.eps`) | `application/postscript` | `495,961` | `05f33c29c5b6...` | No (PostScript plot) |
| `pbio.1001547.s004` | Figure S4 (`.eps`) | `application/postscript` | `551,877` | `f874cb885184...` | No (PostScript plot) |
| `pbio.1001547.s005` | Figure S5 (`.eps`) | `application/postscript` | `485,438` | `8e6ea2f069a0...` | No (PostScript plot) |
| `pbio.1001547.s006` | Text S1 Mathematical Model | `.docx` | `44,225` | `458336186595...` | No (text equations) |

## Next Honest Path
- `FREEZE-SPEC.json` remains byte-for-byte unmodified at SHA-256 `59e11967c35b155b0c1ba72778be086feb6ee95742dc441c4c8a5ef3e8b3f148`.
- Either contact authors / locate an archival tabular release for Sanchez & Gore (2013), or freeze a second public Dryad/Zenodo microbial ecology dataset verified in Stage 1 to carry downloadable CSV/TSV raw trajectory files before opening.
