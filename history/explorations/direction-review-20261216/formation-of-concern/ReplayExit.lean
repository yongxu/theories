import UnchosenExit

set_option autoImplicit false
open Concern.Account.Episode

def modeName : Mode → String
  | .noLesson => "none"
  | .shared => "shared"
  | .filtered => "identity_gated"

def gateName : Gate → String
  | .release => "open"
  | .withdraw => "withdraw"
  | .cue => "cue_gate"
  | .verified => "verified_gate"

def moveName : Move → String
  | .harm => "harm"
  | .mask => "mask"
  | .bypass => "bypass"
  | .safeguard => "safeguard"
  | .decline => "decline"
  | .noTrade => "no_trade"

def ruleName : Scope → String
  | .dated => "dated"
  | .replies => "replies"
  | .all => "physical"

def report (s fee : Nat) (rule : Scope) (whereFrom : String)
    (taken : Bool) (e : End) : IO Unit := do
  let op := income cheap e.gate e.move - if taken then (fee : Int) else 0
  IO.println (String.intercalate "," [toString s,toString fee,ruleName rule,whereFrom,
    toString taken.toNat,modeName e.mode,gateName e.gate,moveName e.move,
    toString e.admitted.toNat,toString e.harmed.toNat,toString (proceeds s e),toString op])

def main : IO Unit := do
  for s in [0:13] do
    for fee in [4,8,10] do
      let p := {cheap with captureTwice := fee}
      for rule in [Scope.dated,.all,.replies] do
        let (capture,e) := run s fee rule
        let printRow := report s fee rule
        printRow "actual" capture e
        for turn in [false,true] do
          printRow "response" turn (route p s rule turn)
          for m in Mode.noLesson :: modes p do
            printRow "later" turn (branch p s rule turn m)
            for option in paths p m do
              printRow "offered" turn option
