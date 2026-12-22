/-
Discord メンバー実効権限判定に必要な権限ビット（ADMINISTRATOR, VIEW_CHANNEL）の符号化。

TORO-RoleSpec と同一のビット番号・解決順序を用いる:
- ADMINISTRATOR (bit 3, 8)
- VIEW_CHANNEL  (bit 10, 1024)

ビットフィールドは多倍長 `Nat` として扱い、64bit を超える将来ビットでもオーバーフローしない。
-/

namespace MemberSpec

/-- Discord 権限ビット番号 -/
def bitAdministrator : Nat := 3
def bitViewChannel : Nat := 10

/-- 実効閲覧権限の計算に必要な 2 ビット射影 -/
structure ViewPerms where
  administrator : Bool := false
  viewChannel : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

namespace ViewPerms

def empty : ViewPerms := {}

def all : ViewPerms :=
  { administrator := true, viewChannel := true }

def or (a b : ViewPerms) : ViewPerms :=
  { administrator := a.administrator || b.administrator
    viewChannel := a.viewChannel || b.viewChannel }

/-- チャンネル上書きの適用: 拒否 (`deny`) を除いてから許可 (`allow`) を加える -/
def applyViewOverwrite (baseView allowView denyView : Bool) : Bool :=
  (baseView && !denyView) || allowView

/-- 多倍長ビットフィールド `Nat` から対象 2 ビットを抽出 -/
def ofNat (n : Nat) : ViewPerms :=
  { administrator := n.testBit bitAdministrator
    viewChannel := n.testBit bitViewChannel }

/-- 対象 2 ビットを `Nat` ビットフィールドへ変換 -/
def toNat (p : ViewPerms) : Nat :=
  (if p.administrator then 1 <<< bitAdministrator else 0) |||
  (if p.viewChannel then 1 <<< bitViewChannel else 0)

end ViewPerms

/-- `TORO-RoleSpec` の `resolveFromParts` と同一順序での実効 `VIEW_CHANNEL` 解決。
  1. 基礎権限の論理和（`@everyone` と保持ロール）で `ADMINISTRATOR` が真なら常に閲覧可 (`true`)
  2. `@everyone` チャンネル上書き（拒否を除いて許可を加える）
  3. 保持ロールのチャンネル上書き集約（全拒否の OR を除いて全許可の OR を加える）
  4. メンバー個別上書き（拒否を除いて許可を加える） -/
def resolveViewFromParts
    (everyoneBase : ViewPerms)
    (heldBases : List ViewPerms)
    (everyoneOw : Option (ViewPerms × ViewPerms))
    (heldOws : List (ViewPerms × ViewPerms))
    (memberOw : Option (ViewPerms × ViewPerms)) : Bool :=
  let base := heldBases.foldl ViewPerms.or everyoneBase
  if base.administrator then
    true
  else
    let afterEveryone :=
      match everyoneOw with
      | some (allow, deny) => ViewPerms.applyViewOverwrite base.viewChannel allow.viewChannel deny.viewChannel
      | none => base.viewChannel
    let roleDeny := heldOws.foldl (fun acc (_, deny) => acc || deny.viewChannel) false
    let roleAllow := heldOws.foldl (fun acc (allow, _) => acc || allow.viewChannel) false
    let afterRoles := ViewPerms.applyViewOverwrite afterEveryone roleAllow roleDeny
    match memberOw with
    | some (allow, deny) => ViewPerms.applyViewOverwrite afterRoles allow.viewChannel deny.viewChannel
    | none => afterRoles

end MemberSpec
