# What the first action leaves two readers able to do

AI-written. Protocol fixed before implementing or running the finite test. The outcome is a statement about an explicitly constructed system. The journal/SQLite handoff is an independent comparison with a different decision maker.

## Frozen question and predictions

The same first task can be finished by retaining a comparison record or spending it. Both actions are always enabled, take one unit and issue the same public success receipt. In separate interventions we fix the first action before the hidden cell is drawn. In either arm every cell (row and column each 0 or 1) is reachable. The action itself is known. The receipt and any first-round observations have the same value for every hidden cell.

At the second round both readers must independently produce the **same tagged report**, either the row with its true value or the column with its true value. A strategy must work on every reachable cell. The row reader sees the row. The column reader sees the column and any record delivered by the deadline. They agree on their rules in advance, with no further communication, queries or extra actions. Time is counted from the start of the second round. Costs and admissibility are fixed for both arms.

| Intervention | Second-round information at the column reader | Deadline | Prediction |
|---|---|---:|---|
| Retain | Equality of row and column at time 1 | 1 | Common report exists |
| Spend | No extra record | 1 | Each can answer separately, no common report |
| Spend, duplicate | Copy of the column at time 1 | 1 | No common report |
| Spend, late substitute | Independently stored row bit at time 2 | 1 | No common report |
| Spend, timely substitute | Same independently stored row bit at time 2 | 2 | Common report exists |

We will enumerate the deterministic local policies over observed symbols, including all four tagged actions. A successful pair in a predicted failure, or no successful pair where one is predicted, overturns that prediction. No scoring by frequency or partial credit. Retain the first discrepancy with its witness. The substitute, if it works, defeats any claim that retaining the original record is necessary across both deadlines.

As a check against choosing a favorable message, try all sixteen single-bit functions of the two coordinates at time 1. Predict success exactly when, at either fixed column, changing the row changes the delivered bit. Compare that prediction with the policy enumeration and preserve discrepancies. Separately, check whether restricting to the actual histories *after* connecting indistinguishable states could create a spurious impossibility via an unreachable state.
