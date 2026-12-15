import ProofAudit
import BeforeThePendingStep
import WhatTestingCosts
import TwoOrdersFromOneRecord
import WhatReturns
import WhenBothReplay
import SamePastBelow

run_cmd Audit.auditModules [
  `SkippingActions, `DuplicateProduction, `AfterTheSameHistory, `BeforeThePendingStep,
  `WhatReturns, `ReversibleBelow, `WhenBothReplay, `SamePastBelow,
  `WhatAChoiceReveals, `TwoOrdersFromOneRecord,
  `AskingAboutTheLaw, `WhenTheProbeMisleads, `WhatTestingCosts
]
