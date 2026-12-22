/-
TORO-MemberSpec CLI エントリポイント。

使い方:
  lake exe memberspec verify <snapshot.json> <policy.json>

不変条件違反が 1 件でもあれば反例 JSON を出力し、終了コード 1 で終了する。
-/
import Lean.Data.Json
import MemberSpec

open Lean MemberSpec

private def loadJsonFile (path : String) : IO Json := do
  let text ← IO.FS.readFile path
  match Json.parse text with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"JSON パース失敗 ({path}): {e}")

private def loadSnapshot (path : String) : IO Snapshot := do
  let j ← loadJsonFile path
  match decodeSnapshot j with
  | .ok s => pure s
  | .error e => throw (IO.userError s!"Snapshot デコード失敗 ({path}): {e}")

private def loadPolicy (path : String) : IO Policy := do
  let j ← loadJsonFile path
  match decodePolicy j with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"Policy デコード失敗 ({path}): {e}")

private def runVerify (snapPath policyPath : String) : IO UInt32 := do
  let s ← loadSnapshot snapPath
  let p ← loadPolicy policyPath
  let cConsole := checkConsoleCapableExact s p
  let cAdmin := checkAdminBitExact s p
  let cDisposed := checkNoDisposedRegrant s p
  let cBot := checkBotRoleStrictlyBots s p
  let violations := findAllViolations s p
  let ok := violations.isEmpty
  let adminRoles := adminBitRoleIds s
  let privRoles := privilegedRoleIds s p
  let report := Json.mkObj [
    ("capturedAt", Json.str s.capturedAt),
    ("policyVersion", Json.str p.policyVersion),
    ("ok", Json.bool ok),
    ("checks", Json.mkObj [
      ("console_capable_members_exact", Json.bool cConsole),
      ("admin_bit_members_exact", Json.bool cAdmin),
      ("no_disposed_member_regrant", Json.bool cDisposed),
      ("bot_role_strictly_bots", Json.bool cBot)
    ]),
    ("roleCount", Json.num s.roles.length),
    ("channelCount", Json.num s.channels.length),
    ("memberCount", Json.num s.members.length),
    ("adminBitRoleIds", Json.arr (adminRoles.map Json.str).toArray),
    ("privilegedRoleIds", Json.arr (privRoles.map Json.str).toArray),
    ("violationCount", Json.num violations.length),
    ("violations", Json.arr (violations.map Counterexample.toJson).toArray)
  ]
  IO.println report.pretty
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify", snapPath, policyPath] => runVerify snapPath policyPath
  | _ =>
    IO.eprintln "使い方:"
    IO.eprintln "  memberspec verify <snapshot.json> <policy.json>"
    return 2
