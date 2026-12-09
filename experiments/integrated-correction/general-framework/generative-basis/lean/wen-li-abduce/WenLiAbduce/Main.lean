import WenLiAbduce.Abduce

set_option genInjectivity false

/-!
# WenLiAbduce.Main — Executable `lean --run` CLI (`wenli-abduce-v1`)

Supports:
- `lean --run WenLiAbduce/Main.lean` (reads stdin: either raw Classical Chinese or JSON `{"text":..., "context":...}`)
- `lean --run WenLiAbduce/Main.lean --batch <jsonl>` (one `wenli-abduce-v1` JSON per line)
- `lean --run WenLiAbduce/Main.lean --text "<str>" [--context "<str>"]`
-/

namespace WenLiAbduce.CLI

private def unescapeJsonChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '\\' then
      match rest with
      | [] => []
      | c2 :: rest2 =>
        let out :=
          if c2 == '"' then '"'
          else if c2 == '\\' then '\\'
          else if c2 == 'n' then '\n'
          else if c2 == 'r' then '\r'
          else if c2 == 't' then '\t'
          else c2
        out :: unescapeJsonChars rest2
    else
      c :: unescapeJsonChars rest

private def readJsonQuotedStrAux : Nat → List Char → List Char → Option String
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, acc, c :: rest =>
    if c == '"' then
      some (String.ofList (unescapeJsonChars acc.reverse))
    else if c == '\\' then
      match rest with
      | [] => none
      | c2 :: rest2 => readJsonQuotedStrAux fuel (c2 :: '\\' :: acc) rest2
    else
      readJsonQuotedStrAux fuel (c :: acc) rest

private def readJsonQuotedStr (body : List Char) : Option String :=
  readJsonQuotedStrAux (body.length + 1) [] body

private def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipWs cs else c :: cs

private def extractJsonStringField (line key : String) : Option String :=
  let keyPat := strToChars (strCat ["\"", key, "\""])
  let rec scan : List Char → Option String
    | [] => none
    | c :: cs =>
      if startsWithChars (c :: cs) keyPat then
        let afterKey := skipWs ((c :: cs).drop keyPat.length)
        match afterKey with
        | [] => scan cs
        | c2 :: rest =>
          if c2 == ':' then
            match skipWs rest with
            | [] => scan cs
            | c3 :: body =>
              if c3 == '"' then readJsonQuotedStr body else scan cs
          else
            scan cs
      else
        scan cs
  scan (strToChars line)

private def trimLineEnd (s : String) : String :=
  let rec dropRight : List Char → List Char
    | [] => []
    | c :: cs =>
      let r := dropRight cs
      if r.isEmpty && (c == '\n' || c == '\r' || c == ' ' || c == '\t') then [] else c :: r
  String.ofList (dropRight (strToChars s))

def processLine (rawLine : String) : Option String :=
  let trimmed := String.ofList (trimChars (strToChars rawLine))
  if trimmed.isEmpty then none
  else if (strToChars trimmed).head? == some '{' then
    let text := (extractJsonStringField trimmed "text").getD ""
    let ctx := (extractJsonStringField trimmed "context").getD ""
    some (renderWorkingSituationJson (abduceWithContext ctx text))
  else
    some (renderWorkingSituationJson (abduceText (trimLineEnd rawLine)))

def runMain (args : List String) : IO UInt32 := do
  match args with
  | "--batch" :: path :: _ =>
    let content ← IO.FS.readFile path
    let lines := content.splitOn "\n"
    for line in lines do
      match processLine line with
      | some out => IO.println out
      | none => pure ()
    return 0
  | "--text" :: txt :: "--context" :: ctx :: _ =>
    IO.println (renderWorkingSituationJson (abduceWithContext ctx txt))
    return 0
  | "--text" :: txt :: _ =>
    IO.println (renderWorkingSituationJson (abduceText txt))
    return 0
  | _ =>
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    let trimmed := String.ofList (trimChars (strToChars content))
    if (strToChars trimmed).head? == some '{' then
      let text := (extractJsonStringField trimmed "text").getD ""
      let ctx := (extractJsonStringField trimmed "context").getD ""
      IO.println (renderWorkingSituationJson (abduceWithContext ctx text))
    else
      IO.println (renderWorkingSituationJson (abduceText (trimLineEnd content)))
    return 0

end WenLiAbduce.CLI

def main (args : List String) : IO UInt32 :=
  WenLiAbduce.CLI.runMain args
