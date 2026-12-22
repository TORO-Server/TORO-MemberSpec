#!/usr/bin/env python3
"""Normalize Discord API guild members (list_guild_members) + roles + channels
into a typed TORO-MemberSpec snapshot JSON.

PII fields (username, global_name, discriminator, nick, avatar, etc.) are
strictly stripped; only (userId, isBot, roleIds) are retained for members.

Optionally emits:
  - a draft Policy JSON (--infer-policy-out) for coordinator review
  - a Lean proof module (--emit-lean) that embeds the snapshot and verifies
    all 4 invariants in the Lean kernel (without native_decide / sorry).

This script performs NO network calls and NEVER fetches data from Discord.
Never commit generated real-data outputs to a public repository.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import sys
from pathlib import Path
from typing import Any

ADMIN_BIT = 1 << 3
VIEW_CHANNEL_BIT = 1 << 10


def load_json(path: Path) -> Any:
    with path.open(encoding="utf-8") as f:
        return json.load(f)


def parse_perm_int(raw: Any, ctx: str) -> int:
    if isinstance(raw, bool):
        raise ValueError(f"{ctx}: bool is not a valid permission bitfield")
    if isinstance(raw, int):
        if raw < 0:
            raise ValueError(f"{ctx}: negative permission bitfield: {raw}")
        return raw
    if isinstance(raw, str):
        val = int(raw)
        if val < 0:
            raise ValueError(f"{ctx}: negative permission bitfield: {raw}")
        return val
    raise ValueError(f"{ctx}: expected int or decimal string, got {type(raw).__name__}")


def normalize_roles(raw_roles: Any) -> tuple[list[dict[str, Any]], str]:
    if isinstance(raw_roles, dict) and "roles" in raw_roles:
        raw_roles = raw_roles["roles"]
    if not isinstance(raw_roles, list):
        raise ValueError("roles JSON must be a list (or object with 'roles' list)")

    roles: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    everyone_id: str | None = None

    for i, r in enumerate(raw_roles):
        rid = str(r["id"])
        if rid in seen_ids:
            raise ValueError(f"duplicate role id: {rid}")
        seen_ids.add(rid)
        name = str(r["name"])
        if name == "@everyone":
            if everyone_id is not None:
                raise ValueError("multiple @everyone roles found")
            everyone_id = rid
        perm = parse_perm_int(r.get("permissions", "0"), f"role[{i}].permissions")
        roles.append(
            {
                "id": rid,
                "name": name,
                "position": int(r.get("position", 0)),
                "managed": bool(r.get("managed", False)),
                "permissions": str(perm),
            }
        )

    if everyone_id is None:
        raise ValueError("@everyone role not found in roles JSON")

    roles.sort(key=lambda x: (-x["position"], x["id"]))
    return roles, everyone_id


def normalize_channels(raw_channels: Any) -> list[dict[str, Any]]:
    if isinstance(raw_channels, dict) and "channels" in raw_channels:
        raw_channels = raw_channels["channels"]
    if not isinstance(raw_channels, list):
        raise ValueError("channels JSON must be a list (or object with 'channels' list)")

    channels: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    for i, c in enumerate(raw_channels):
        cid = str(c["id"])
        if cid in seen_ids:
            raise ValueError(f"duplicate channel id: {cid}")
        seen_ids.add(cid)

        if "permissionOverwrites" in c and "permission_overwrites" not in c:
            raise ValueError(
                f"channel[{i}] ({cid}) has 'permissionOverwrites' instead of Discord API 'permission_overwrites'; "
                "input appears to be an already-normalized snapshot JSON"
            )
        ows: list[dict[str, Any]] = []
        for j, ow in enumerate(c.get("permission_overwrites") or []):
            raw_type = ow.get("type")
            if raw_type in (0, "0", "role"):
                kind = "role"
            elif raw_type in (1, "1", "member"):
                kind = "member"
            else:
                raise ValueError(f"channel[{i}].permission_overwrites[{j}].type: unknown type {raw_type!r}")
            allow = parse_perm_int(ow.get("allow", "0"), f"channel[{i}].ow[{j}].allow")
            deny = parse_perm_int(ow.get("deny", "0"), f"channel[{i}].ow[{j}].deny")
            ows.append(
                {
                    "kind": kind,
                    "targetId": str(ow["id"]),
                    "allow": str(allow),
                    "deny": str(deny),
                }
            )

        channels.append(
            {
                "id": cid,
                "name": str(c["name"]),
                "channelType": int(c.get("type", 0)),
                "permissionOverwrites": ows,
            }
        )

    channels.sort(key=lambda x: (x["channelType"], x["id"]))
    return channels


def extract_members_list(raw_members: Any, ctx: str) -> list[dict[str, Any]]:
    if isinstance(raw_members, dict):
        if "members" in raw_members:
            raw_members = raw_members["members"]
        elif "data" in raw_members:
            raw_members = raw_members["data"]
    if not isinstance(raw_members, list):
        raise ValueError(f"{ctx}: guild members JSON must be a list (or object with 'members'/'data' list)")
    return raw_members


def normalize_members(raw_pages: list[tuple[str, Any]]) -> list[dict[str, Any]]:
    """Normalize one or more Discord API `list_guild_members` pages."""
    members: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    for ctx, raw_page in raw_pages:
        items = extract_members_list(raw_page, ctx)
        for i, item in enumerate(items):
            if not isinstance(item, dict):
                raise ValueError(f"{ctx}[{i}]: member entry must be an object")
            if "userId" in item and "user" not in item:
                raise ValueError(
                    f"{ctx}[{i}]: has 'userId' instead of Discord API 'user' object; "
                    "input appears to be already normalized"
                )
            user = item.get("user")
            if not isinstance(user, dict) or "id" not in user:
                raise ValueError(f"{ctx}[{i}]: missing required 'user.id' field")
            uid = str(user["id"])
            if not uid or not uid.isdigit():
                raise ValueError(f"{ctx}[{i}]: user.id must be a numeric snowflake string, got {uid!r}")
            if uid in seen_ids:
                raise ValueError(f"{ctx}[{i}]: duplicate member user.id: {uid}")
            seen_ids.add(uid)

            raw_bot = user.get("bot", False)
            if not isinstance(raw_bot, bool):
                raise ValueError(f"{ctx}[{i}]: user.bot must be a boolean, got {raw_bot!r}")

            raw_roles = item.get("roles", [])
            if not isinstance(raw_roles, list):
                raise ValueError(f"{ctx}[{i}]: roles must be a list")
            role_ids = sorted({str(rid) for rid in raw_roles})
            for rid in role_ids:
                if not rid or not rid.isdigit():
                    raise ValueError(f"{ctx}[{i}]: role id must be a numeric snowflake string, got {rid!r}")

            # Intentionally drop all personal fields (username, nick, global_name, avatar, etc.)
            members.append(
                {
                    "userId": uid,
                    "isBot": raw_bot,
                    "roleIds": role_ids,
                }
            )

    members.sort(key=lambda x: x["userId"])
    return members


def _apply_view_ow(base: bool, allow: bool, deny: bool) -> bool:
    return (base and not deny) or allow


def member_has_admin_bit(snapshot: dict[str, Any], member: dict[str, Any]) -> bool:
    role_map = {r["id"]: int(r["permissions"]) for r in snapshot["roles"]}
    ev = role_map.get(snapshot["everyoneRoleId"], 0)
    if (ev & ADMIN_BIT) != 0:
        return True
    return any((role_map.get(rid, 0) & ADMIN_BIT) != 0 for rid in member["roleIds"])


def member_can_view_channel(snapshot: dict[str, Any], channel: dict[str, Any], member: dict[str, Any]) -> bool:
    if member_has_admin_bit(snapshot, member):
        return True
    role_map = {r["id"]: int(r["permissions"]) for r in snapshot["roles"]}
    ev_id = snapshot["everyoneRoleId"]
    base_view = (role_map.get(ev_id, 0) & VIEW_CHANNEL_BIT) != 0
    for rid in member["roleIds"]:
        if (role_map.get(rid, 0) & VIEW_CHANNEL_BIT) != 0:
            base_view = True

    ev_ow = next(
        (ow for ow in channel["permissionOverwrites"] if ow["kind"] == "role" and ow["targetId"] == ev_id),
        None,
    )
    after_ev = base_view
    if ev_ow is not None:
        after_ev = _apply_view_ow(
            after_ev,
            (int(ev_ow["allow"]) & VIEW_CHANNEL_BIT) != 0,
            (int(ev_ow["deny"]) & VIEW_CHANNEL_BIT) != 0,
        )

    role_deny = False
    role_allow = False
    held_set = set(member["roleIds"])
    for ow in channel["permissionOverwrites"]:
        if ow["kind"] == "role" and ow["targetId"] in held_set:
            if (int(ow["deny"]) & VIEW_CHANNEL_BIT) != 0:
                role_deny = True
            if (int(ow["allow"]) & VIEW_CHANNEL_BIT) != 0:
                role_allow = True
    after_roles = _apply_view_ow(after_ev, role_allow, role_deny)

    mem_ow = next(
        (ow for ow in channel["permissionOverwrites"] if ow["kind"] == "member" and ow["targetId"] == member["userId"]),
        None,
    )
    if mem_ow is not None:
        return _apply_view_ow(
            after_roles,
            (int(mem_ow["allow"]) & VIEW_CHANNEL_BIT) != 0,
            (int(mem_ow["deny"]) & VIEW_CHANNEL_BIT) != 0,
        )
    return after_roles


def infer_policy_draft(snapshot: dict[str, Any]) -> dict[str, Any]:
    """Generate a draft policy JSON from a snapshot (requires coordinator approval)."""
    roles = snapshot["roles"]
    channels = snapshot["channels"]
    members = snapshot["members"]

    console_names = {"サーバーコンソール", "代替サーバーコンソール", "サーモンサーバーコンソール", "重役", "console", "executive"}
    priv_names = {"Owner", "Admin", "BOT", "Developer", "Moderator"}
    bot_names = {"BOT", "ActiveBot"}

    console_ids = [c["id"] for c in channels if c["name"] in console_names]
    designated_priv_ids = sorted(
        {
            r["id"]
            for r in roles
            if r["name"] in priv_names or (int(r["permissions"]) & ADMIN_BIT) != 0
        }
    )
    bot_role_ids = [r["id"] for r in roles if r["name"] in bot_names]

    ch_map = {c["id"]: c for c in channels}
    allowed_console = [
        m["userId"]
        for m in members
        if any(member_can_view_channel(snapshot, ch_map[cid], m) for cid in console_ids if cid in ch_map)
    ]
    allowed_admin = [m["userId"] for m in members if member_has_admin_bit(snapshot, m)]

    return {
        "policyVersion": "draft-1",
        "consoleChannelIds": console_ids,
        "designatedPrivilegedRoleIds": designated_priv_ids,
        "botRoleIds": bot_role_ids,
        "allowedConsoleMemberIds": allowed_console,
        "allowedAdminBitMemberIds": allowed_admin,
        "disposedGrants": [],
    }


def lean_str(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def emit_lean_module(
    snapshot: dict[str, Any],
    policy: dict[str, Any] | None,
    namespace: str,
    include_proofs: bool,
) -> str:
    lines: list[str] = [
        "/-",
        "自動生成ファイル（scripts/normalize_members.py）。",
        f"スナップショット取得時刻: {snapshot['capturedAt']}",
        "注意: 実データから生成された場合、公開リポジトリへコミットしてはならない。",
        "-/",
        "import MemberSpec.Theorems",
        "import MemberSpec.Verify",
        "",
        # 442 メンバー規模の実データでは、by decide が Lean 既定の maxRecDepth (512) を超え、
        # 4 定理中 3 件が "maximum recursion depth" で失敗した（不変条件の不成立ではない）。
        # 100000 を指定した同一生成物は終了コード 0（約 15.6 秒）で検証を通過した。
        # import は先頭でなければならないため、import 直後に置く。
        "set_option maxRecDepth 100000",
        "",
        f"namespace {namespace}",
        "open MemberSpec",
        "",
    ]

    def str_list(xs: list[str]) -> str:
        return "[" + ", ".join(lean_str(x) for x in xs) + "]"

    lines.append("def snapshot : Snapshot :=")
    lines.append(f"  {{ capturedAt := {lean_str(snapshot['capturedAt'])}")
    lines.append(f"    everyoneRoleId := {lean_str(snapshot['everyoneRoleId'])}")
    lines.append("    roles := [")
    for idx, r in enumerate(snapshot["roles"]):
        sep = "," if idx + 1 < len(snapshot["roles"]) else ""
        lines.append(
            f"      {{ id := {lean_str(r['id'])}, name := {lean_str(r['name'])}, "
            f"position := {r['position']}, managed := {'true' if r['managed'] else 'false'}, "
            f"permissions := {r['permissions']} }}{sep}"
        )
    lines.append("    ]")
    lines.append("    channels := [")
    for idx, c in enumerate(snapshot["channels"]):
        sep = "," if idx + 1 < len(snapshot["channels"]) else ""
        lines.append(
            f"      {{ id := {lean_str(c['id'])}, name := {lean_str(c['name'])}, "
            f"channelType := {c['channelType']},"
        )
        if not c["permissionOverwrites"]:
            lines.append(f"        permissionOverwrites := [] }}{sep}")
        else:
            lines.append("        permissionOverwrites := [")
            for j, ow in enumerate(c["permissionOverwrites"]):
                ow_sep = "," if j + 1 < len(c["permissionOverwrites"]) else ""
                kind = ".role" if ow["kind"] == "role" else ".member"
                lines.append(
                    f"          {{ kind := {kind}, targetId := {lean_str(ow['targetId'])}, "
                    f"allow := {ow['allow']}, deny := {ow['deny']} }}{ow_sep}"
                )
            lines.append(f"        ] }}{sep}")
    lines.append("    ]")
    lines.append("    members := [")
    for idx, m in enumerate(snapshot["members"]):
        sep = "," if idx + 1 < len(snapshot["members"]) else ""
        lines.append(
            f"      {{ userId := {lean_str(m['userId'])}, isBot := {'true' if m['isBot'] else 'false'}, "
            f"roleIds := {str_list(m['roleIds'])} }}{sep}"
        )
    lines.append("    ] }")
    lines.append("")

    if policy is not None:
        lines.append("def policy : Policy :=")
        lines.append(f"  {{ policyVersion := {lean_str(policy.get('policyVersion', '1'))}")
        lines.append(f"    consoleChannelIds := {str_list(policy['consoleChannelIds'])}")
        lines.append(f"    designatedPrivilegedRoleIds := {str_list(policy['designatedPrivilegedRoleIds'])}")
        lines.append(f"    botRoleIds := {str_list(policy['botRoleIds'])}")
        lines.append(f"    allowedConsoleMemberIds := {str_list(policy['allowedConsoleMemberIds'])}")
        lines.append(f"    allowedAdminBitMemberIds := {str_list(policy['allowedAdminBitMemberIds'])}")
        if not policy["disposedGrants"]:
            lines.append("    disposedGrants := [] }")
        else:
            lines.append("    disposedGrants := [")
            for j, dg in enumerate(policy["disposedGrants"]):
                sep = "," if j + 1 < len(policy["disposedGrants"]) else ""
                lines.append(
                    f"      {{ userId := {lean_str(dg['userId'])}, "
                    f"roleId := {lean_str(dg['roleId'])}, "
                    f"reason := {lean_str(dg.get('reason', ''))} }}{sep}"
                )
            lines.append("    ] }")
        lines.append("")

        if include_proofs:
            lines.append("theorem inv_console_capable_exact : ConsoleCapableMembersExactProp snapshot policy :=")
            lines.append("  checkConsoleCapableExact_sound snapshot policy (by decide)")
            lines.append("")
            lines.append("theorem inv_admin_bit_exact : AdminBitMembersExactProp snapshot policy :=")
            lines.append("  checkAdminBitExact_sound snapshot policy (by decide)")
            lines.append("")
            lines.append("theorem inv_no_disposed_regrant : NoDisposedMemberRegrantProp snapshot policy :=")
            lines.append("  checkNoDisposedRegrant_sound snapshot policy (by decide)")
            lines.append("")
            lines.append("theorem inv_bot_role_strictly_bots : BotRoleStrictlyBotsProp snapshot policy :=")
            lines.append("  checkBotRoleStrictlyBots_sound snapshot policy (by decide)")
            lines.append("")

    lines.append(f"end {namespace}")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description="Normalize Discord guild members/roles/channels JSON")
    ap.add_argument(
        "--members",
        required=True,
        nargs="+",
        type=Path,
        help="One or more Discord API list_guild_members response JSON files",
    )
    ap.add_argument("--roles", required=True, type=Path, help="Discord roles JSON path")
    ap.add_argument("--channels", required=True, type=Path, help="Discord channels JSON path")
    ap.add_argument("--captured-at", default=None, help="ISO-8601 capture timestamp")
    ap.add_argument("--out", type=Path, help="Output normalized snapshot JSON path")
    ap.add_argument("--policy", type=Path, help="Approved policy JSON path (used for --emit-lean)")
    ap.add_argument("--infer-policy-out", type=Path, help="Write draft inferred policy JSON path")
    ap.add_argument("--emit-lean", type=Path, help="Output Lean module path")
    ap.add_argument("--namespace", default="MemberSpec.Local", help="Lean namespace for --emit-lean")
    ap.add_argument("--no-proofs", action="store_true", help="Emit data only without theorem declarations")
    args = ap.parse_args()

    raw_pages = [(str(p), load_json(p)) for p in args.members]
    roles, everyone_id = normalize_roles(load_json(args.roles))
    channels = normalize_channels(load_json(args.channels))
    members = normalize_members(raw_pages)
    captured_at = args.captured_at or dt.datetime.now(dt.timezone.utc).isoformat()

    snapshot = {
        "capturedAt": captured_at,
        "everyoneRoleId": everyone_id,
        "roles": roles,
        "channels": channels,
        "members": members,
    }

    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(snapshot, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    policy: dict[str, Any] | None = None
    if args.policy:
        policy = load_json(args.policy)
    elif args.infer_policy_out:
        policy = infer_policy_draft(snapshot)

    if args.infer_policy_out:
        args.infer_policy_out.parent.mkdir(parents=True, exist_ok=True)
        args.infer_policy_out.write_text(json.dumps(policy, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    if args.emit_lean:
        args.emit_lean.parent.mkdir(parents=True, exist_ok=True)
        lean_src = emit_lean_module(
            snapshot=snapshot,
            policy=policy,
            namespace=args.namespace,
            include_proofs=not args.no_proofs,
        )
        args.emit_lean.write_text(lean_src, encoding="utf-8")

    summary = {
        "capturedAt": captured_at,
        "roleCount": len(roles),
        "channelCount": len(channels),
        "memberCount": len(members),
        "botMemberCount": sum(1 for m in members if m["isBot"]),
        "adminBitRoleCount": sum(1 for r in roles if (int(r["permissions"]) & ADMIN_BIT) != 0),
    }
    print(json.dumps(summary, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
