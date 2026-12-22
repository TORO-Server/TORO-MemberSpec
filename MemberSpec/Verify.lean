/-
4 不変条件の反例検出、特権ロール一覧出力、および JSON 入出力。
外部パッケージ依存なし（Lean 標準の `Lean.Data.Json` のみ使用）。
-/
import Lean.Data.Json
import MemberSpec.Invariants

namespace MemberSpec

open Lean

/-! ## 反例検出 -/

def findViolationsConsoleCapable (s : Snapshot) (p : Policy) : List Counterexample :=
  let chViol := p.consoleChannelIds.filterMap (fun cid =>
    match s.findChannel? cid with
    | some _ => none
    | none =>
      some { invariant := "console_capable_members_exact"
             channelId := some cid
             message := s!"コンソール系チャンネル {cid} がスナップショット内に存在しない" })
  let extra := s.members.filterMap (fun m =>
    if memberIsConsoleCapable s p m && !p.allowedConsoleMemberIds.contains m.userId then
      let viewable := p.consoleChannelIds.filter (fun cid =>
        match s.findChannel? cid with
        | some c => memberCanViewChannel s c m
        | none => false)
      some { invariant := "console_capable_members_exact"
             userId := some m.userId
             isBot := some m.isBot
             channelId := viewable.head?
             message := s!"許可外メンバー {m.userId} (isBot={m.isBot}) がコンソール系チャンネルを閲覧可能 (roles={m.roleIds}, channels={viewable})" }
    else none)
  let missing := p.allowedConsoleMemberIds.filterMap (fun uid =>
    if s.members.any (fun m => m.userId == uid && memberIsConsoleCapable s p m) then
      none
    else
      match s.findMember? uid with
      | none =>
        some { invariant := "console_capable_members_exact"
               userId := some uid
               message := s!"許可集合のメンバー {uid} がスナップショット内に存在しない" }
      | some m =>
        some { invariant := "console_capable_members_exact"
               userId := some uid
               isBot := some m.isBot
               message := s!"許可集合のメンバー {uid} がコンソール系チャンネルの閲覧権限を持たない (roles={m.roleIds})" })
  chViol ++ extra ++ missing

def findViolationsAdminBit (s : Snapshot) (p : Policy) : List Counterexample :=
  let extra := s.members.filterMap (fun m =>
    if memberHasAdminBit s m && !p.allowedAdminBitMemberIds.contains m.userId then
      let admRoles :=
        (if roleHasAdmin s s.everyoneRoleId then [s.everyoneRoleId] else []) ++
        m.roleIds.filter (roleHasAdmin s)
      some { invariant := "admin_bit_members_exact"
             userId := some m.userId
             roleId := admRoles.head?
             isBot := some m.isBot
             message := s!"許可外メンバー {m.userId} (isBot={m.isBot}) が ADMINISTRATOR ビット保持ロールを保有 (adminRoles={admRoles})" }
    else none)
  let missing := p.allowedAdminBitMemberIds.filterMap (fun uid =>
    if s.members.any (fun m => m.userId == uid && memberHasAdminBit s m) then
      none
    else
      match s.findMember? uid with
      | none =>
        some { invariant := "admin_bit_members_exact"
               userId := some uid
               message := s!"ADMINISTRATOR 許可集合のメンバー {uid} がスナップショット内に存在しない" }
      | some m =>
        some { invariant := "admin_bit_members_exact"
               userId := some uid
               isBot := some m.isBot
               message := s!"ADMINISTRATOR 許可集合のメンバー {uid} が ADMINISTRATOR ビット保持ロールを持たない (roles={m.roleIds})" })
  extra ++ missing

def findViolationsNoDisposedRegrant (s : Snapshot) (p : Policy) : List Counterexample :=
  p.disposedGrants.flatMap (fun dg =>
    s.members.filterMap (fun m =>
      if m.userId == dg.userId && m.roleIds.contains dg.roleId then
        some { invariant := "no_disposed_member_regrant"
               userId := some m.userId
               roleId := some dg.roleId
               isBot := some m.isBot
               message := s!"処分済み組 (user={dg.userId}, role={dg.roleId}) が再付与されている (reason={dg.reason})" }
      else none))

def findViolationsBotRoleStrictlyBots (s : Snapshot) (p : Policy) : List Counterexample :=
  s.members.flatMap (fun m =>
    p.botRoleIds.filterMap (fun rid =>
      if m.roleIds.contains rid && !m.isBot then
        let rname := match s.findRole? rid with | some r => r.name | none => rid
        some { invariant := "bot_role_strictly_bots"
               userId := some m.userId
               roleId := some rid
               isBot := some m.isBot
               message := s!"非 Bot メンバー {m.userId} (isBot=false) が BOT ロール {rname} ({rid}) を保持している" }
      else none))

def findAllViolations (s : Snapshot) (p : Policy) : List Counterexample :=
  findViolationsConsoleCapable s p ++
  findViolationsAdminBit s p ++
  findViolationsNoDisposedRegrant s p ++
  findViolationsBotRoleStrictlyBots s p

/-! ## JSON デコーダ -/

private def parseNatField (j : Json) (key : String) : Except String Nat := do
  let v ← j.getObjVal? key
  match v with
  | .str s =>
    match s.toNat? with
    | some n => pure n
    | none => throw s!"{key}: 整数文字列のパースに失敗: {s}"
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then
      pure n.mantissa.toNat
    else
      throw s!"{key}: 非負整数でない数値: {n}"
  | _ => throw s!"{key}: 文字列または整数が必要"

private def getBoolOr (j : Json) (key : String) (d : Bool) : Bool :=
  match j.getObjVal? key with
  | .ok (.bool b) => b
  | _ => d

private def getStrOr (j : Json) (key : String) (d : String) : String :=
  match j.getObjVal? key with
  | .ok (.str s) => s
  | _ => d

private def getNatOr (j : Json) (key : String) (d : Nat) : Nat :=
  match parseNatField j key with
  | .ok n => n
  | .error _ => d

private def getStrList (j : Json) (key : String) : Except String (List String) := do
  let arr ← j.getObjValAs? (Array String) key
  pure arr.toList

def decodeOverwrite (j : Json) : Except String Overwrite := do
  let kindVal ← j.getObjVal? "kind"
  let kind ← match kindVal with
    | .str "role" => pure OverwriteKind.role
    | .str "member" => pure OverwriteKind.member
    | .num n =>
      if n.mantissa == 0 && n.exponent == 0 then pure OverwriteKind.role
      else if n.mantissa == 1 && n.exponent == 0 then pure OverwriteKind.member
      else throw s!"overwrite.kind: 未知の種別 {n}"
    | _ => throw "overwrite.kind: 'role'|'member'|0|1 が必要"
  let targetId ← j.getObjValAs? String "targetId"
  let allow ← parseNatField j "allow"
  let deny ← parseNatField j "deny"
  pure { kind, targetId, allow, deny }

def decodeRole (j : Json) : Except String Role := do
  let id ← j.getObjValAs? String "id"
  let name ← j.getObjValAs? String "name"
  let permissions ← parseNatField j "permissions"
  let position := getNatOr j "position" 0
  let managed := getBoolOr j "managed" false
  pure { id, name, position, managed, permissions }

def decodeChannel (j : Json) : Except String Channel := do
  let id ← j.getObjValAs? String "id"
  let name ← j.getObjValAs? String "name"
  let channelType := getNatOr j "channelType" 0
  let owArr ← match j.getObjVal? "permissionOverwrites" with
    | .ok (.arr a) => pure a
    | .ok _ => throw "channel.permissionOverwrites: 配列が必要"
    | .error _ => pure #[]
  let permissionOverwrites ← owArr.toList.mapM decodeOverwrite
  pure { id, name, channelType, permissionOverwrites }

def decodeMember (j : Json) : Except String Member := do
  let userId ← j.getObjValAs? String "userId"
  let isBot := getBoolOr j "isBot" false
  let roleIds ← getStrList j "roleIds"
  pure { userId, isBot, roleIds }

def decodeSnapshot (j : Json) : Except String Snapshot := do
  let capturedAt ← j.getObjValAs? String "capturedAt"
  let everyoneRoleId ← j.getObjValAs? String "everyoneRoleId"
  let rolesArr ← j.getObjValAs? (Array Json) "roles"
  let chArr ← j.getObjValAs? (Array Json) "channels"
  let memArr ← j.getObjValAs? (Array Json) "members"
  let roles ← rolesArr.toList.mapM decodeRole
  let channels ← chArr.toList.mapM decodeChannel
  let members ← memArr.toList.mapM decodeMember
  pure { capturedAt, everyoneRoleId, roles, channels, members }

def decodeDisposedGrant (j : Json) : Except String DisposedGrant := do
  let userId ← j.getObjValAs? String "userId"
  let roleId ← j.getObjValAs? String "roleId"
  let reason := getStrOr j "reason" ""
  pure { userId, roleId, reason }

def decodePolicy (j : Json) : Except String Policy := do
  let policyVersion := getStrOr j "policyVersion" "1"
  let consoleChannelIds ← getStrList j "consoleChannelIds"
  let designatedPrivilegedRoleIds ← getStrList j "designatedPrivilegedRoleIds"
  let botRoleIds ← getStrList j "botRoleIds"
  let allowedConsoleMemberIds ← getStrList j "allowedConsoleMemberIds"
  let allowedAdminBitMemberIds ← getStrList j "allowedAdminBitMemberIds"
  let dgArr ← j.getObjValAs? (Array Json) "disposedGrants"
  let disposedGrants ← dgArr.toList.mapM decodeDisposedGrant
  pure { policyVersion, consoleChannelIds, designatedPrivilegedRoleIds, botRoleIds,
         allowedConsoleMemberIds, allowedAdminBitMemberIds, disposedGrants }

/-! ## JSON エンコーダ -/

def Counterexample.toJson (ce : Counterexample) : Json :=
  Json.mkObj [
    ("invariant", Json.str ce.invariant),
    ("userId", match ce.userId with | some s => Json.str s | none => Json.null),
    ("roleId", match ce.roleId with | some s => Json.str s | none => Json.null),
    ("channelId", match ce.channelId with | some s => Json.str s | none => Json.null),
    ("isBot", match ce.isBot with | some b => Json.bool b | none => Json.null),
    ("message", Json.str ce.message)
  ]

end MemberSpec
