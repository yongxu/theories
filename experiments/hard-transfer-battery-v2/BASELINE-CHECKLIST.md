# Engineering Reliability & Decision-Analysis One-Page Checklist

*A concise practitioner reference synthesized from standard published operational disciplines: Site Reliability Engineering (Beyer et al., Google SRE), Progressive Delivery & Control Safety, Defense-in-Depth / OWASP Security Controls, and Structured Cost–Benefit & Risk Decision Analysis.*

---

## 1. Monitoring, Alerting & Error Budgets (SRE)
- **Define hard Service-Level Objectives (SLOs) and resource budgets:** Track measurable failure thresholds (latency, reserve capacity, error budgets) rather than relying solely on high-level health summaries.
- **Alert on actionable symptoms before budget exhaustion:** Choose monitors whose detection time plus remediation time (`MTTD + MTTR`) fits safely inside the time to failure (`MTTF`).
- **Weigh observability overhead:** Monitoring itself consumes system resources (CPU, power, operator attention); account for measurement cost alongside signal accuracy and false-alarm rates.
- **Avoid green-dashboard complacency:** Passing tests or normal pilot runs verify performance only under tested conditions; stress-test failure modes and degraded regimes explicitly.

## 2. Progressive Delivery & Safe Change Management
- **Validate pre- and post-change states in staging:** Run full integration and load checks on both current and target configurations before touching production.
- **Roll out incrementally with canary gates:** Prefer phased or node-by-node rolling deployments over simultaneous big-bang cutovers to limit blast radius and retain a fast rollback path.
- **Check cross-component compatibility during mixed states:** When components interact across a network or shared resource, verify version/parameter compatibility during intermediate transition states—not only at the start and end states.
- **Gate each rollout phase on live telemetry:** Confirm healthy metrics and physical/system convergence before advancing a rollout to the next node or phase.

## 3. Defense-in-Depth, Least Privilege & Human-in-the-Loop Controls
- **Separate trust boundaries and enforce least privilege:** Partition inputs and actions by source trust level (authenticated internal consoles, locked structured records, external untrusted data) rather than treating all inputs uniformly.
- **Layer independent controls (defense-in-depth):** Combine orthogonal defenses (e.g., source/permission gating plus content filtering) so an attacker must defeat multiple independent layers.
- **Use human-in-the-loop (HITL) review for ambiguous high-impact actions—within capacity:** Human approval is a strong safeguard for ambiguous high-consequence requests, but operator alert fatigue degrades review quality sharply when queue volume exceeds staffing capacity.
- **Audit assumptions continuously:** Periodically verify access-control lists, permission boundaries, and reviewer accuracy; adjust routing whenever reviewer accuracy or threat mixes drift.

## 4. Cost–Benefit, Sensitivity & Precautionary Decision Analysis
- **Quantify direct and indirect payoffs explicitly:** Write down resource constraints, net benefits, counterparty leverage, and break-even thresholds before arguing for a policy.
- **Run sensitivity and break-even analysis on uncertain parameters:** When a key causal parameter is uncertain or delayed, compute the exact threshold where the optimal decision flips rather than assuming a single point estimate.
- **Distinguish expected-value optimization from tail-risk precaution:** When worst-case downside is severe or irreversible and empirical records are shorter than the plausible lag, precautionary risk management can justify hedging while better evidence is gathered.
- **Separate factual/economic analysis from stakeholder value judgments:** Clearly identify who gains, who bears uncompensated or irreversible losses, what quantitative models can settle, and what rests on governance commitments or shared priorities.
