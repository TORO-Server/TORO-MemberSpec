# TORO-MemberSpec

Discord 特権ロール保有メンバー集合（`TORO-RoleSpec` の前提 `NoAdminHeld` を閉じる対象 d-2）の Lean 4 形式仕様と検証ツール。

> 本リポジトリは公開前提である。実サーバーのユーザー ID・ロール ID・チャンネル ID・個人名・スナップショット JSON は一切含まない。実データは実行時に外部ファイルから与える。

## 対象不変条件

| 不変条件 | 内容 |
| --- | --- |
| `console_capable_members_exact` | 指定コンソール系チャンネルがすべて存在し、少なくとも 1 つを実効閲覧できるメンバー ID 集合がポリシーの許可集合と完全一致する |
| `admin_bit_members_exact` | `ADMINISTRATOR` ビット（bit 3）保持ロールを持つメンバー ID 集合が許可集合と完全一致する |
| `no_disposed_member_regrant` | 処分済みとして記録された `(userId, roleId)` の組が再付与されていない |
| `bot_role_strictly_bots` | `botRoleIds` に含まれるロールを保持するのは `isBot = true` のメンバーのみ |

## 構成

- `MemberSpec/Permissions.lean` — 実効 `VIEW_CHANNEL` 解決に必要な 2 ビット（`ADMINISTRATOR`, `VIEW_CHANNEL`）と解決規則（`TORO-RoleSpec` 互換順序）
- `MemberSpec/Model.lean` — `Member` / `Role` / `Channel` / `Overwrite` / `Snapshot` / `DisposedGrant` / `Policy` / `Counterexample` および特権ロール集合 `privilegedRoleIds`
- `MemberSpec/Invariants.lean` — 4 不変条件の命題定義と判定可能チェッカー
- `MemberSpec/Theorems.lean` — 解決規則・特権ロール集合の性質定理、`NoAdminHeld` 接続定理、各チェッカーの健全性定理
- `MemberSpec/Verify.lean` — 反例検出と JSON 入出力
- `MemberSpec/SyntheticProof.lean` — 架空の合成データに対する 4 不変条件の証明と 4 種の故障注入反例証明
- `Main.lean` — CLI（`lake exe memberspec`）
- `scripts/normalize_members.py` — Discord API `list_guild_members` 応答（＋ `roles` / `channels`）から正規化スナップショット JSON / 下書きポリシー JSON / Lean 検証モジュールを生成（取得自体は行わない。`username` 等の個人識別情報は破棄する）
- `scripts/inject_fault.py` — スナップショットの写しへ未知ユーザーの特権ロール付与・人間への BOT ロール付与・処分済み組の再付与を注入する故障注入ヘルパー
- `scripts/test_synthetic.py` — 合成データのみを用いた E2E 検証

## ポリシー JSON 形式

```json
{
  "policyVersion": "1",
  "consoleChannelIds": ["200000000000000001", "200000000000000002"],
  "designatedPrivilegedRoleIds": ["100000000000000002", "100000000000000003"],
  "botRoleIds": ["100000000000000002"],
  "allowedConsoleMemberIds": ["400000000000000001", "400000000000000003"],
  "allowedAdminBitMemberIds": ["400000000000000001", "400000000000000003"],
  "disposedGrants": [
    {
      "userId": "400000000000000005",
      "roleId": "100000000000000004",
      "reason": "synthetic revoked grant"
    }
  ]
}
```

## 使い方

### ビルドと合成データ試験

```sh
lake build
python3 scripts/test_synthetic.py
```

### 外部スナップショットの正規化と検証

```sh
python3 scripts/normalize_members.py \
  --members /path/to/guild_members_p1.json \
  --roles /path/to/roles.json \
  --channels /path/to/channels.json \
  --captured-at "2026-12-22T00:00:00Z" \
  --out local/snapshot.json \
  --infer-policy-out local/policy.draft.json \
  --emit-lean MemberSpec/LocalSnapshot.lean

# CLI 検証（違反が 1 件でもあれば終了コード 1）
lake exe memberspec verify local/snapshot.json local/policy.json

# Lean カーネル検証
lake env lean MemberSpec/LocalSnapshot.lean
```

ページネーションで複数ファイルに分かれた `list_guild_members` 応答は `--members page1.json page2.json` のように渡せる。`local/` と `MemberSpec/LocalSnapshot.lean` は `.gitignore` 対象である。

### 故障注入

```sh
# 未知ユーザーへの特権ロール付与
python3 scripts/inject_fault.py \
  --snapshot local/snapshot.json \
  --out local/faulty_unknown.json \
  --user-id 400000000000000099 \
  --role-name Admin

# 人間メンバーへの BOT ロール付与
python3 scripts/inject_fault.py \
  --snapshot local/snapshot.json \
  --out local/faulty_human_bot.json \
  --user-id 400000000000000006 \
  --role-name BOT

lake exe memberspec verify local/faulty_unknown.json local/policy.json
```
