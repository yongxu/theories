# Declarative General Bridge Specs (`wen-bridge-spec/v1`)

Compact declarative JSON specs compiled by [`../synth_bridge.py`](../synth_bridge.py)
against the exported cones in [`../export/GeneralCorpus.lean`](../export/GeneralCorpus.lean)
to produce zero-axiom, bidirectionally transported, `Guard.run`-verified
`WenBridges.General.<Module>.lean` files.

## Commands

```bash
# Regenerate all bridges from specs/
python3 -B -O wen/bridges/general/synth_bridge.py --all

# Check byte-for-byte reproducibility against committed .lean files
python3 -B -O wen/bridges/general/synth_bridge.py --all --check

# Synthesize a single spec
python3 -B -O wen/bridges/general/synth_bridge.py --spec wen/bridges/general/specs/<name>.json
```

## Supported Patterns

- `relational_prop`: parses any universe-polymorphic relational/logical cone
  from `GeneralCorpus.lean` (connectives `False`, `Not`, `And`, `Or`, `Exists`,
  `Eq`), generates constructor-only connective bijections, entry-wise `Iff`s,
  bidirectional `wenFromDao` / `daoFromWen` transports, `Guard.Spec`, and
  `#print axioms`.
- `nat_scale_right_cancellative`: bridges `RightCancellative` on exported
  `nat_is_ordered_scale` to `Dao.Core.Dissipation.OrderedScale.natOrderedScaleRightCancellative`.
- `nat_scale_interchange`: bridges four-term `add` interchange on exported `Nat`
  to `Dao.Core.Dissipation.OrderedScale.natOrderedScaleInterchange`.

## Specs

| Spec | Law | Dao Theorem | Generated Module |
|---|---|---|---|
| `cd_nat_right_cancellative.json` | `自然尺度右消\|cd_nat_right_cancellative` | `OrderedScale.natOrderedScaleRightCancellative` | `../DissipationRightCancBridge.lean` |
| `cd_nat_interchange.json` | `自然尺度互换\|cd_nat_interchange` | `OrderedScale.natOrderedScaleInterchange` | `../DissipationInterchangeBridge.lean` |
| `ck_lawvere_gap_unsaid.json` | `隙不可言\|canon_k_gapUnsaid` | `Openness.gapUnsaid` | `../OpennessCanonBridge.lean` |
| `cs_total_refutes_crossed.json` | `全序斥交叉\|canon_s_total_refutes_crossed_relations` | `OrderAndCycles.totalRefutesCrossedRelations` | `../StructureCanonBridge.lean` |

## Anti-cheating

Every generated file runs `WenBridges.General.Guard.run` at compile time and
checks:
- exact restated statement types match both exported cone and Dao theorem;
- entry-wise `Iff`s and glue helpers never reach either target theorem and
  never cite unauthorized outside theorems;
- both `wenFromDao` and `daoFromWen` transports strictly satisfy reach rules;
- all guarded declarations carry strictly `#[]` axioms.
