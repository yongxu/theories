import ProofAudit
import SharedCalendar

run_cmd Audit.auditModules [
  `ExactTarget, `SlowNear, `AllStations, `CoarseDensity,
  `ReceiverSplit, `Appointments, `IntegerDates, `MixAppointments,
  `DeliveryChords, `RepresentingEvents, `ScheduledEcho, `ChosenDial,
  `ActualSchedule, `TooSoon, `CommonWord, `TwoTimes,
  `LocalKeys, `Shortest, `Crossing, `TwoSignals,
  `SixLegs, `FreshBits, `Congestion, `Calendar,
  `SitesAt, `ActualDates, `FixedMargin, `SharedCalendar,
  `WriteRun, `ReadTogether
]
