# Cross-Domain 道理 / Wisdom Structural Spec Checker (`daoli_translator`)

*AI-written (28 November 2026). Pure Python 3 standard library using exact `int`/`Fraction` arithmetic (`json.loads(..., parse_float=Fraction)`); zero paid APIs; strictly local per [AGENTS.md](../../AGENTS.md) Rule 7.*

## What this tool is (and is not)

Different languages and disciplines—AI alignment engineering, ecology, organizational governance, and classical wisdom traditions—describe recurring structural patterns in incompatible vocabularies. `daoli_translator` is an **exact-rational structural spec checker and 5-case worked library** (NOT an automatic prose-to-formalism parser: a human or AI encodes a scenario into the 6-slot JSON schema, and the checker evaluates exact arithmetic inequalities, premise alignment, threat-model-scoped safeguards, mandatory Rule 2 falsifiers, and exact receipt-verified Lean declaration anchors):

1. **Sustaining Reserves & Renewal** (`initial`, `floor`, `renewal_per_step`, `draw_per_step`, `safe_draw_per_step` — all validated non-negative exact rationals)
2. **Couplings & Blind Spots** (`observed_channels` vs. `sustaining_channels`, `has_room_to_optimize_unread` — cleanly separating `OBSTRUCTED`, `BLIND_UNCONSTRAINED`, and `GUARDED`)
3. **Rule-Reset / Capture Loop** (`rule_resets_from_favored_share`, `shaping_becomes_target`, `external_loss_enters_rule`)
4. **Cadence & Viability Cone** (dimensionally consistent exact `Fraction` check: `floor + max(0, draw + iface_upkeep - renewal) * lag + switchover_draw <= initial` and `safe_draw + iface_upkeep <= renewal`)
5. **Concurrent Serialization & Complementary Witnesses** (threat-model gated via `concurrent_drawers` and `strategic_or_split_facade_risk`)
6. **One-Way Dependents (`not_entails` Boundary)** — explicitly separating dynamical viability from the open ethical commitment of 生生.

Every case enforces **explicit non-empty string `Rule 2` falsifiers**, explicit `parameter_provenance`, exact overlap vs. divergence from Lean, and `"overall_certification": "NEVER_CERTIFIED_BY_STATIC_SPEC"`. With `--verify-lean`, every Lean anchor must match an **exact full-qualified declaration name inside a `status == "passed"` Lean verification receipt** (`becoming-verification.json`, `periphery-manifest.json` receipts, or `experiments/shared-grammar-coordination/lean-audit.json` checked against live `source_sha256`).

## Built-in Five Cross-Paradigm Case Specs

| Case ID | Domain / Language | Structural Status | Key Structural Reading |
|---|---|---|---|
| `ai_rlhf_self_refit_judge` | AI Alignment Engineering | `OBSTRUCTED` | Coupling blindness + self-refit capture + cadence shortfall (`10 < 13`) + active concurrency/facade gaps + open one-way boundary |
| `ecological_fishery_mussel_bed` | Ecological Commons (`IN1`) | `GUARDED` (boats) / `ETHICAL_BOUNDARY_OPEN` (mussel bed) | Steady 50-ton catch holds stock at `60 >= 40` (boats safe) while breaching the mussel bed's `70`-ton threshold (`40 <= 60 < 70`) |
| `org_kpi_goodhart_ratchet` | Organizations & Institutions | `OBSTRUCTED` | KPI blindness + promotion capture + quarterly cadence shortfall (`12 < 15`) + stale concurrent draws |
| `classical_laozi_ch77_compounding` | Classical Daoism (老子 77 章) | `OBSTRUCTED` | Illustrative reading parameters map 「损不足以奉有余」 onto `ClosedCapture` + `fed_from_beyond`, while separating cosmology from `not_entails` |
| `classical_guoyu_he_shi_shengwu` | Classical Wisdom (《国语》/ `THEWAY.md`) | `GUARDED` | Illustrative viable configuration for 「和实生物，同则不继」 inside the viability cone + complementary witnesses + 生生 scope |

## Reproduce locally

```bash
cd experiments/daoli-translator
python3 -B -O -m unittest discover -s tests -v
python3 -B -O -m daoli_translator list
python3 -B -O -m daoli_translator diagnose all --verify-lean
```

**Rule 2 boundary:** Checking a spec evaluates only the finite rational model parameters written into that spec; matching any real pipeline, organization, or classical text to those premises remains fallible recognition.
