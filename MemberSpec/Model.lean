/-
ギルドメンバー集合、特権ロール集合、チャンネル上書き、ポリシー、反例のデータモデル。
-/
import MemberSpec.Permissions

namespace MemberSpec

abbrev UserId := String
abbrev RoleId := String
abbrev ChannelId := String

/-- チャンネル上書きの対象種別 -/
inductive OverwriteKind where
  | role
  | member
  deriving Repr, DecidableEq, Inhabited

/-- チャンネル上の権限上書き（allow/deny は生の多倍長ビットフィールド `Nat`） -/
structure Overwrite where
  kind : OverwriteKind
  targetId : String
  allow : Nat
  deny : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-- ロール定義 -/
structure Role where
  id : RoleId
  name : String
  position : Nat := 0
  managed : Bool := false
  permissions : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-- チャンネル定義 -/
structure Channel where
  id : ChannelId
  name : String
  channelType : Nat := 0
  permissionOverwrites : List Overwrite := []
  deriving Repr, DecidableEq, BEq, Inhabited

/-- ギルドメンバー定義（個人名・ニックネーム等の個人識別情報は保持しない） -/
structure Member where
  userId : UserId
  isBot : Bool := false
  roleIds : List RoleId := []
  deriving Repr, DecidableEq, BEq, Inhabited

/-- スナップショット全体（検証結果には必ず `capturedAt` を添える） -/
structure Snapshot where
  capturedAt : String
  everyoneRoleId : RoleId
  roles : List Role
  channels : List Channel
  members : List Member
  deriving Repr, DecidableEq, BEq, Inhabited

/-- 処分済みとして記録されたメンバーとロールの組 -/
structure DisposedGrant where
  userId : UserId
  roleId : RoleId
  reason : String := ""
  deriving Repr, DecidableEq, BEq, Inhabited

/-- 承認済み特権ロール保有メンバーポリシー。
実 ID はリポジトリに書かず、実行時の外部 JSON から与える。 -/
structure Policy where
  /-- ポリシー形式バージョン -/
  policyVersion : String := "1"
  /-- コンソール系チャンネル ID（`console_capable_members_exact` の対象） -/
  consoleChannelIds : List ChannelId
  /-- 統括が明示指定する特権ロール ID（`ADMINISTRATOR` ビット保持ロールに加えて特権扱い） -/
  designatedPrivilegedRoleIds : List RoleId
  /-- BOT ロール ID（`bot_role_strictly_bots` の対象） -/
  botRoleIds : List RoleId
  /-- コンソール系チャンネルを閲覧可能な許可メンバー ID の完全一致集合 -/
  allowedConsoleMemberIds : List UserId
  /-- `ADMINISTRATOR` ビット保持ロールを保有する許可メンバー ID の完全一致集合 -/
  allowedAdminBitMemberIds : List UserId
  /-- 処分済みメンバー×ロール組（`no_disposed_member_regrant` の禁止対象） -/
  disposedGrants : List DisposedGrant
  deriving Repr, DecidableEq, BEq, Inhabited

/-- 反例レコード -/
structure Counterexample where
  invariant : String
  userId : Option UserId := none
  roleId : Option RoleId := none
  channelId : Option ChannelId := none
  isBot : Option Bool := none
  message : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-! ## スナップショットに対する検索・権限判定ヘルパー -/

def Snapshot.findRole? (s : Snapshot) (rid : RoleId) : Option Role :=
  s.roles.find? (fun r => r.id == rid)

def Snapshot.findChannel? (s : Snapshot) (cid : ChannelId) : Option Channel :=
  s.channels.find? (fun c => c.id == cid)

def Snapshot.findMember? (s : Snapshot) (uid : UserId) : Option Member :=
  s.members.find? (fun m => m.userId == uid)

def roleViewPerms (s : Snapshot) (rid : RoleId) : ViewPerms :=
  match s.findRole? rid with
  | some r => ViewPerms.ofNat r.permissions
  | none => ViewPerms.empty

def roleHasAdmin (s : Snapshot) (rid : RoleId) : Bool :=
  (roleViewPerms s rid).administrator

def roleOverwriteFor (c : Channel) (rid : RoleId) : Option (ViewPerms × ViewPerms) :=
  match c.permissionOverwrites.find? (fun ow => ow.kind == .role && ow.targetId == rid) with
  | some ow => some (ViewPerms.ofNat ow.allow, ViewPerms.ofNat ow.deny)
  | none => none

def memberOverwriteFor (c : Channel) (uid : UserId) : Option (ViewPerms × ViewPerms) :=
  match c.permissionOverwrites.find? (fun ow => ow.kind == .member && ow.targetId == uid) with
  | some ow => some (ViewPerms.ofNat ow.allow, ViewPerms.ofNat ow.deny)
  | none => none

/-- `ADMINISTRATOR` ビットを保持するロール ID 一覧 -/
def adminBitRoleIds (s : Snapshot) : List RoleId :=
  s.roles.filterMap (fun r =>
    if r.permissions.testBit bitAdministrator then some r.id else none)

/-- 特権ロール集合（`ADMINISTRATOR` ビット保持ロール ∪ 統括指定の特権ロール）。 -/
def privilegedRoleIds (s : Snapshot) (p : Policy) : List RoleId :=
  (adminBitRoleIds s ++ p.designatedPrivilegedRoleIds).eraseDups

/-- メンバーが指定ロールを保持しているか（`@everyone` は暗黙保持とみなす） -/
def memberHoldsRole (s : Snapshot) (m : Member) (rid : RoleId) : Bool :=
  rid == s.everyoneRoleId || m.roleIds.contains rid

/-- メンバーが `ADMINISTRATOR` ビット保持ロール（`@everyone` を含む）を保持しているか -/
def memberHasAdminBit (s : Snapshot) (m : Member) : Bool :=
  roleHasAdmin s s.everyoneRoleId || m.roleIds.any (roleHasAdmin s)

/-- メンバーがあるチャンネルを実効権限として閲覧可能か -/
def memberCanViewChannel (s : Snapshot) (c : Channel) (m : Member) : Bool :=
  let everyoneBase := roleViewPerms s s.everyoneRoleId
  let heldBases := m.roleIds.map (roleViewPerms s)
  let everyoneOw := roleOverwriteFor c s.everyoneRoleId
  let heldOws := m.roleIds.filterMap (roleOverwriteFor c)
  let memberOw := memberOverwriteFor c m.userId
  resolveViewFromParts everyoneBase heldBases everyoneOw heldOws memberOw

/-- メンバーがコンソール系チャンネルの少なくとも 1 つを閲覧できる実効権限を持つか -/
def memberIsConsoleCapable (s : Snapshot) (p : Policy) (m : Member) : Bool :=
  p.consoleChannelIds.any (fun cid =>
    match s.findChannel? cid with
    | some c => memberCanViewChannel s c m
    | none => false)

end MemberSpec
