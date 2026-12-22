/-
公開リポジトリ同梱の合成フィクスチャ（実 ID・実値を一切含まない架空データ）に対する
4 不変条件の証明、および故障注入 4 種の反例証明。
-/
import MemberSpec.Theorems
import MemberSpec.Verify

namespace MemberSpec.Synthetic

def roleEveryone : Role :=
  { id := "100000000000000001", name := "@everyone", position := 0, permissions := 1049600 }

def roleBot : Role :=
  { id := "100000000000000002", name := "BOT", position := 10, managed := false, permissions := 8 }

def roleOwner : Role :=
  { id := "100000000000000003", name := "Owner", position := 9, permissions := 269485112 }

def roleAdmin : Role :=
  { id := "100000000000000004", name := "Admin", position := 8, permissions := 269485104 }

def roleMod : Role :=
  { id := "100000000000000005", name := "Moderator", position := 7, permissions := 1049600 }

def roleMember : Role :=
  { id := "100000000000000006", name := "Member", position := 1, permissions := 1049600 }

def chConsole : Channel :=
  { id := "200000000000000001", name := "console", channelType := 0,
    permissionOverwrites := [
      { kind := .role, targetId := roleEveryone.id, allow := 0, deny := 1024 },
      { kind := .role, targetId := roleAdmin.id, allow := 1024, deny := 0 }
    ] }

def chExecutive : Channel :=
  { id := "200000000000000002", name := "executive", channelType := 0,
    permissionOverwrites := [
      { kind := .role, targetId := roleEveryone.id, allow := 0, deny := 1024 },
      { kind := .role, targetId := roleAdmin.id, allow := 1024, deny := 0 },
      { kind := .role, targetId := roleOwner.id, allow := 1024, deny := 0 }
    ] }

def chPublic : Channel :=
  { id := "200000000000000003", name := "general", channelType := 0,
    permissionOverwrites := [
      { kind := .role, targetId := roleEveryone.id, allow := 1024, deny := 0 }
    ] }

def memOwner : Member :=
  { userId := "400000000000000001", isBot := false, roleIds := [roleOwner.id] }

def memAdmin : Member :=
  { userId := "400000000000000002", isBot := false, roleIds := [roleAdmin.id] }

def memBot : Member :=
  { userId := "400000000000000003", isBot := true, roleIds := [roleBot.id] }

def memMod : Member :=
  { userId := "400000000000000004", isBot := false, roleIds := [roleMod.id] }

def memDisposed : Member :=
  { userId := "400000000000000005", isBot := false, roleIds := [roleMember.id] }

def memGeneral : Member :=
  { userId := "400000000000000006", isBot := false, roleIds := [roleMember.id] }

def snapshot : Snapshot :=
  { capturedAt := "2026-01-01T00:00:00Z"
    everyoneRoleId := roleEveryone.id
    roles := [roleEveryone, roleBot, roleOwner, roleAdmin, roleMod, roleMember]
    channels := [chConsole, chExecutive, chPublic]
    members := [memOwner, memAdmin, memBot, memMod, memDisposed, memGeneral] }

def policy : Policy :=
  { policyVersion := "1"
    consoleChannelIds := [chConsole.id, chExecutive.id]
    designatedPrivilegedRoleIds := [roleBot.id, roleOwner.id, roleAdmin.id, roleMod.id]
    botRoleIds := [roleBot.id]
    allowedConsoleMemberIds := [memOwner.userId, memAdmin.userId, memBot.userId]
    allowedAdminBitMemberIds := [memOwner.userId, memBot.userId]
    disposedGrants := [
      { userId := memDisposed.userId, roleId := roleAdmin.id, reason := "synthetic revoked grant" }
    ] }

/-! ## 合成データに対する 4 不変条件の証明 -/

theorem inv_console_capable_exact : ConsoleCapableMembersExactProp snapshot policy :=
  checkConsoleCapableExact_sound snapshot policy (by decide)

theorem inv_admin_bit_exact : AdminBitMembersExactProp snapshot policy :=
  checkAdminBitExact_sound snapshot policy (by decide)

theorem inv_no_disposed_regrant : NoDisposedMemberRegrantProp snapshot policy :=
  checkNoDisposedRegrant_sound snapshot policy (by decide)

theorem inv_bot_role_strictly_bots : BotRoleStrictlyBotsProp snapshot policy :=
  checkBotRoleStrictlyBots_sound snapshot policy (by decide)

/-! ## 故障注入の反例証明 -/

/-- 故障1: 未知ユーザーへ特権ロール（Admin）を付与 -/
def memUnknownPriv : Member :=
  { userId := "400000000000000099", isBot := false, roleIds := [roleAdmin.id] }

def faultyUnknownPrivSnapshot : Snapshot :=
  { snapshot with members := snapshot.members ++ [memUnknownPriv] }

theorem fault_unknown_user_privileged_breaks_console :
    ¬ ConsoleCapableMembersExactProp faultyUnknownPrivSnapshot policy := by
  intro h
  have hCap : memberIsConsoleCapable faultyUnknownPrivSnapshot policy memUnknownPriv = true := by
    decide
  have hMem : memUnknownPriv ∈ faultyUnknownPrivSnapshot.members := by
    simp [faultyUnknownPrivSnapshot]
  have hIn := h.2.1 memUnknownPriv hMem hCap
  simp [policy, memUnknownPriv, memOwner, memAdmin, memBot] at hIn

/-- 故障2: 未知ユーザーへ ADMINISTRATOR ビット保持ロール（Owner）を付与 -/
def memUnknownAdmin : Member :=
  { userId := "400000000000000098", isBot := false, roleIds := [roleOwner.id] }

def faultyUnknownAdminSnapshot : Snapshot :=
  { snapshot with members := snapshot.members ++ [memUnknownAdmin] }

theorem fault_unknown_user_admin_breaks_admin_bit :
    ¬ AdminBitMembersExactProp faultyUnknownAdminSnapshot policy := by
  intro h
  have hAdm : memberHasAdminBit faultyUnknownAdminSnapshot memUnknownAdmin = true := by
    decide
  have hMem : memUnknownAdmin ∈ faultyUnknownAdminSnapshot.members := by
    simp [faultyUnknownAdminSnapshot]
  have hIn := h.1 memUnknownAdmin hMem hAdm
  simp [policy, memUnknownAdmin, memOwner, memBot] at hIn

/-- 故障3: 人間メンバー（isBot = false）へ BOT ロールを付与 -/
def memHumanBot : Member :=
  { memGeneral with roleIds := [roleMember.id, roleBot.id] }

def faultyHumanBotSnapshot : Snapshot :=
  { snapshot with members := [memOwner, memAdmin, memBot, memMod, memDisposed, memHumanBot] }

theorem fault_human_bot_role_breaks_bot_strict :
    ¬ BotRoleStrictlyBotsProp faultyHumanBotSnapshot policy := by
  intro h
  have hIsBot := h memHumanBot
    (by simp [faultyHumanBotSnapshot])
    roleBot.id
    (by simp [policy])
    (by simp [memHumanBot])
  simp [memHumanBot, memGeneral] at hIsBot

/-- 故障4: 処分済みメンバーへ剥奪済みロール（Admin）を再付与 -/
def memRegranted : Member :=
  { memDisposed with roleIds := [roleMember.id, roleAdmin.id] }

def faultyRegrantSnapshot : Snapshot :=
  { snapshot with members := [memOwner, memAdmin, memBot, memMod, memRegranted, memGeneral] }

theorem fault_disposed_regrant_breaks_no_disposed :
    ¬ NoDisposedMemberRegrantProp faultyRegrantSnapshot policy := by
  intro h
  have hNot := h { userId := memDisposed.userId, roleId := roleAdmin.id, reason := "synthetic revoked grant" }
    (by simp [policy])
    memRegranted
    (by simp [faultyRegrantSnapshot])
    (by rfl)
  simp [memRegranted] at hNot

end MemberSpec.Synthetic
