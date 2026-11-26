import HandoffPolicy
import Lean.Data.Json

/-! AI-written JSON exporter. It unfolds each synthesized policy at all physical receipts,
including any branch that the deliberately incomplete pricing alphabet did not charge. -/

open Lean Becoming.EndogenousHeadroomDP HandoffPolicy

namespace HandoffPolicy.Export

def remedyName : Remedy → String
  | .a => "a"
  | .b => "b"
  | .both => "both"

def receiptName : Receipt → String
  | .a => "a"
  | .b => "b"
  | .unknown => "unknown"

def debitJson : ExtNat → Json
  | .fin n => toJson n
  | .inf => .null

def policyJson {k : Nat} : Strategy Probe Receipt Remedy k → Json
  | .stop r => Json.mkObj [("stop", toJson (remedyName r))]
  | .probe .inspect next =>
    Json.mkObj [("probe", toJson "inspect"),
      ("branches", Json.mkObj (receipts.map fun o => (receiptName o, policyJson (next o))))]

def profileJson (p : Profile) : Json :=
  Json.mkObj [("witness", toJson p.witness), ("grant_b", toJson p.grantB),
    ("omit_b", toJson p.omitB), ("value", debitJson (value p)),
    ("cost", debitJson (cost p)), ("policy", policyJson (policy p))]

def profiles : List Profile :=
  let flags := [false, true]
  flags.flatMap fun witness =>
    flags.flatMap fun grantB =>
      flags.map fun omitB => ⟨witness, grantB, omitB⟩

end HandoffPolicy.Export

def main : IO Unit := do
  let profiles := HandoffPolicy.Export.profiles.map HandoffPolicy.Export.profileJson
  IO.println (Json.mkObj [("profiles", .arr profiles.toArray)]).compress
