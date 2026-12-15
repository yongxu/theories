import ProofAudit
import BeforeThePendingStep
import WhatTestingCosts

run_cmd Audit.auditModules [
  `SkippingActions, `DuplicateProduction, `AfterTheSameHistory, `BeforeThePendingStep,
  `AskingAboutTheLaw, `WhenTheProbeMisleads, `WhatTestingCosts
]
