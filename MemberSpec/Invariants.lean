/-
計画書 d-2 の 4 不変条件の形式仕様と、判定可能チェッカー。

1. `console_capable_members_exact`: コンソール系チャンネル閲覧可能なメンバー集合が許可集合と一致する
2. `admin_bit_members_exact`: ADMINISTRATOR 保持ロールを持つメンバー集合が許可集合と一致する
3. `no_disposed_member_regrant`: 処分済みとして記録されたメンバーとロールの組が再付与されていない
4. `bot_role_strictly_bots`: BOT ロールを保持するのは bot フラグのあるメンバーのみ

健全性証明は `MemberSpec/Theorems.lean` に置く。
-/
import MemberSpec.Model

namespace MemberSpec

/-! ## 不変条件の仕様命題 -/

/-- `console_capable_members_exact`:
指定されたコンソール系チャンネルがすべてスナップショット内に存在し、
かつ少なくとも 1 つのコンソール系チャンネルを閲覧できる実効権限を持つメンバー ID の集合が
`p.allowedConsoleMemberIds` と完全一致する。 -/
def ConsoleCapableMembersExactProp (s : Snapshot) (p : Policy) : Prop :=
  (∀ cid ∈ p.consoleChannelIds, ∃ c ∈ s.channels, c.id = cid) ∧
  (∀ m ∈ s.members, memberIsConsoleCapable s p m = true → m.userId ∈ p.allowedConsoleMemberIds) ∧
  (∀ uid ∈ p.allowedConsoleMemberIds,
    ∃ m ∈ s.members, m.userId = uid ∧ memberIsConsoleCapable s p m = true)

/-- `admin_bit_members_exact`:
`ADMINISTRATOR` ビット保持ロールを持つメンバー ID の集合が
`p.allowedAdminBitMemberIds` と完全一致する。 -/
def AdminBitMembersExactProp (s : Snapshot) (p : Policy) : Prop :=
  (∀ m ∈ s.members, memberHasAdminBit s m = true → m.userId ∈ p.allowedAdminBitMemberIds) ∧
  (∀ uid ∈ p.allowedAdminBitMemberIds,
    ∃ m ∈ s.members, m.userId = uid ∧ memberHasAdminBit s m = true)

/-- `no_disposed_member_regrant`:
処分済みとして記録された `(userId, roleId)` の組が、いかなるメンバーにも再付与されていない。 -/
def NoDisposedMemberRegrantProp (s : Snapshot) (p : Policy) : Prop :=
  ∀ dg ∈ p.disposedGrants, ∀ m ∈ s.members,
    m.userId = dg.userId → dg.roleId ∉ m.roleIds

/-- `bot_role_strictly_bots`:
`p.botRoleIds` に含まれるロールを保持するメンバーはすべて `isBot = true` である。 -/
def BotRoleStrictlyBotsProp (s : Snapshot) (p : Policy) : Prop :=
  ∀ m ∈ s.members, ∀ rid ∈ p.botRoleIds,
    rid ∈ m.roleIds → m.isBot = true

/-- 4 不変条件すべての連言 -/
def AllInvariantsProp (s : Snapshot) (p : Policy) : Prop :=
  ConsoleCapableMembersExactProp s p ∧
  AdminBitMembersExactProp s p ∧
  NoDisposedMemberRegrantProp s p ∧
  BotRoleStrictlyBotsProp s p

/-! ## 判定可能チェッカー -/

def checkConsoleCapableExact (s : Snapshot) (p : Policy) : Bool :=
  let chExist := p.consoleChannelIds.all (fun cid =>
    match s.findChannel? cid with
    | some _ => true
    | none => false)
  let noExtra := s.members.all (fun m =>
    !memberIsConsoleCapable s p m || p.allowedConsoleMemberIds.contains m.userId)
  let noMissing := p.allowedConsoleMemberIds.all (fun uid =>
    s.members.any (fun m => m.userId == uid && memberIsConsoleCapable s p m))
  chExist && noExtra && noMissing

def checkAdminBitExact (s : Snapshot) (p : Policy) : Bool :=
  let noExtra := s.members.all (fun m =>
    !memberHasAdminBit s m || p.allowedAdminBitMemberIds.contains m.userId)
  let noMissing := p.allowedAdminBitMemberIds.all (fun uid =>
    s.members.any (fun m => m.userId == uid && memberHasAdminBit s m))
  noExtra && noMissing

def checkNoDisposedRegrant (s : Snapshot) (p : Policy) : Bool :=
  p.disposedGrants.all (fun dg =>
    s.members.all (fun m =>
      !(m.userId == dg.userId) || !m.roleIds.contains dg.roleId))

def checkBotRoleStrictlyBots (s : Snapshot) (p : Policy) : Bool :=
  s.members.all (fun m =>
    p.botRoleIds.all (fun rid =>
      !m.roleIds.contains rid || m.isBot))

def checkAll (s : Snapshot) (p : Policy) : Bool :=
  checkConsoleCapableExact s p &&
  checkAdminBitExact s p &&
  checkNoDisposedRegrant s p &&
  checkBotRoleStrictlyBots s p

end MemberSpec
