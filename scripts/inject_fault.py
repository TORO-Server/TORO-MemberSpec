#!/usr/bin/env python3
"""Fault injection helper for normalized TORO-MemberSpec snapshot JSON.

Injects a role grant into a copy of the snapshot without modifying the source file:
  - add a new unknown member with a privileged role (default mode: grant-role)
  - grant a role (e.g. BOT role) to an existing human member
  - regrant a disposed (userId, roleId) pair
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path


def resolve_role_id(snap: dict, role_id: str | None, role_name: str | None) -> tuple[str, str]:
    for r in snap["roles"]:
        if role_id and r["id"] == role_id:
            return r["id"], r["name"]
        if not role_id and role_name and r["name"] == role_name:
            return r["id"], r["name"]
    raise SystemExit("target role not found")


def main() -> int:
    ap = argparse.ArgumentParser(description="Inject a member/role grant fault into a snapshot copy")
    ap.add_argument("--snapshot", required=True, type=Path, help="Input normalized snapshot JSON")
    ap.add_argument("--out", required=True, type=Path, help="Output fault-injected snapshot JSON")
    ap.add_argument("--user-id", required=True, help="Target user ID (existing or new unknown ID)")
    ap.add_argument("--role-id", help="Target role ID")
    ap.add_argument("--role-name", help="Target role name (used if --role-id omitted)")
    ap.add_argument(
        "--is-bot",
        choices=["true", "false"],
        default="false",
        help="isBot flag when creating a new member (default: false)",
    )
    args = ap.parse_args()

    snap = json.loads(args.snapshot.read_text(encoding="utf-8"))
    mutated = copy.deepcopy(snap)
    rid, rname = resolve_role_id(mutated, args.role_id, args.role_name)

    existing = next((m for m in mutated["members"] if m["userId"] == args.user_id), None)
    created_new = False
    if existing is None:
        existing = {
            "userId": args.user_id,
            "isBot": args.is_bot == "true",
            "roleIds": [rid],
        }
        mutated["members"].append(existing)
        created_new = True
    elif rid not in existing["roleIds"]:
        existing["roleIds"].append(rid)
        existing["roleIds"].sort()

    mutated["members"].sort(key=lambda m: m["userId"])
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(mutated, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    print(
        json.dumps(
            {
                "injected": True,
                "userId": args.user_id,
                "isBot": existing["isBot"],
                "roleId": rid,
                "roleName": rname,
                "createdNewMember": created_new,
            },
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
