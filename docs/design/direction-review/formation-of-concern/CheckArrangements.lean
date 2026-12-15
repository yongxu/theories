import ProofAudit
import BeforeThePendingStep
import WhatTestingCosts
import TwoOrdersFromOneRecord
import WhatReturns
import WhenBothReplay
import SamePastBelow
import EarlierOccurrence
import FromThisStart
import WhenClearingHelps

run_cmd Audit.auditModules [
  `SkippingActions, `DuplicateProduction, `AfterTheSameHistory, `BeforeThePendingStep,
  `OneChangeSuffices, `FromThisStart, `WhenClearingHelps, `EarlierOccurrence,
  `WhatReturns, `ReversibleBelow, `WhenBothReplay, `SamePastBelow,
  `WhatAChoiceReveals, `TwoOrdersFromOneRecord,
  `AskingAboutTheLaw, `WhenTheProbeMisleads, `WhatTestingCosts
]
