/- Host-side audit commands appended to the source exported by kernel op 2
   (with Lean imported by the audit driver). Force the actual checked decoder
   constructors in the elaborator. No proof or logical declaration uses this tool. -/
namespace FiniteRowAudit
open Lean Meta Elab Command Term

private def readDigit (expression : Expr) : MetaM Nat := do
  let .str parent code := (← whnf expression).getAppFn.constName! | throwError "expected a digit"
  unless parent == ``DaoliKernelExport.FW.Digit do throwError "unexpected digit type {parent}"
  let [_, c] := code.toList | throwError "bad digit constructor {code}"
  if c >= '0' && c <= '9' then return c.toNat - '0'.toNat
  if c >= 'a' && c <= 'f' then return 10 + c.toNat - 'a'.toNat
  throwError "bad hex digit {code}"

private def readBytes (value : Expr) : MetaM ByteArray := do
  let mut bytes := ByteArray.empty
  let mut xs := value
  repeat
    let cell ← whnf xs
    let tag := cell.getAppFn.constName!
    if tag == ``DaoliKernelExport.List.nil then break
    unless tag == ``DaoliKernelExport.List.cons do throwError "expected a byte list constructor"
    let fields := cell.getAppArgs
    let byte ← whnf fields[1]!
    unless byte.getAppFn.constName! == ``DaoliKernelExport.FW.Byte.mk do throwError "expected an octet"
    let digits := byte.getAppArgs
    bytes := bytes.push ((16 * (← readDigit digits[0]!) + (← readDigit digits[1]!)).toUInt8)
    xs := fields[2]!
  return bytes

-- Both addresses and both contexts are distinct in this two-state model.
noncomputable def model (claim : DaoliKernelExport.FW.ClaimCore) : DaoliKernelExport.FW.FinModel :=
  let firstState := DaoliKernelExport.Nat.zero
  let secondState := DaoliKernelExport.Nat.succ firstState
  DaoliKernelExport.FW.FinModel.mk (DaoliKernelExport.Nat.succ secondState) firstState secondState firstState secondState firstState secondState (fun _ => DaoliKernelExport.FW.profile claim)

elab "#auditFinite " claim:term : command => liftTermElabM do
  let cl ← elabTerm claim (some (mkConst ``DaoliKernelExport.FW.ClaimCore))
  let m := mkApp (mkConst ``model) cl
  let bit ← whnf (mkApp2 (mkConst ``DaoliKernelExport.FW.b1_replay) m cl)
  let result ← whnf (mkApp2 (mkConst ``DaoliKernelExport.FW.emit_dcert_bytes) m cl)
  match bit.getAppFn.constName!, result.getAppFn.constName! with
  | ``DaoliKernelExport.Bool.false, ``DaoliKernelExport.FW.Result.error => IO.println "REFUSED"
  | ``DaoliKernelExport.Bool.true, ``DaoliKernelExport.FW.Result.ok =>
    let bytes ← readBytes result.getAppArgs.back!
    IO.println s!"{bytes.toList.map UInt8.toNat}"
  | _, _ => throwError "replay disagrees with emission on {cl}"
end FiniteRowAudit
