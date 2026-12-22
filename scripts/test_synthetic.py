#!/usr/bin/env python3
"""End-to-end verification using synthetic (non-real) fixtures only."""

from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SYN = ROOT / "examples" / "synthetic"
EXE = ROOT / ".lake" / "build" / "bin" / "memberspec"


def run(cmd: list[str], cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=cwd, text=True, encoding="utf-8",capture_output=True, check=False)


def main() -> int:
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        snap = tmp / "snapshot.json"
        draft_policy = tmp / "draft_policy.json"
        faulty_unknown = tmp / "faulty_unknown_priv.json"
        faulty_unknown_admin = tmp / "faulty_unknown_admin.json"
        faulty_human_bot = tmp / "faulty_human_bot.json"
        faulty_regrant = tmp / "faulty_regrant.json"
        lean_ok = tmp / "GeneratedOk.lean"
        lean_bad = tmp / "GeneratedBad.lean"

        # 1. Normalize synthetic Discord API fixtures (guild_members, roles, channels)
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "normalize_members.py"),
                "--members", str(SYN / "guild_members.json"),
                "--roles", str(SYN / "roles.json"),
                "--channels", str(SYN / "channels.json"),
                "--captured-at", "2026-01-01T00:00:00Z",
                "--out", str(snap),
                "--policy", str(SYN / "policy.json"),
                "--emit-lean", str(lean_ok),
            ]
        )
        assert r.returncode == 0, f"normalize_members failed: {r.stderr}"

        # 1b. Confirm PII fields are stripped from normalized snapshot
        snap_text = snap.read_text(encoding="utf-8")
        for forbidden in ("username", "global_name", "nick", "avatar", "discriminator", "FakeOwner"):
            assert forbidden not in snap_text, f"PII field/value leaked into normalized snapshot: {forbidden}"

        # 1c. Confirm inferred draft policy passes against the synthetic snapshot
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "normalize_members.py"),
                "--members", str(SYN / "guild_members.json"),
                "--roles", str(SYN / "roles.json"),
                "--channels", str(SYN / "channels.json"),
                "--captured-at", "2026-01-01T00:00:00Z",
                "--infer-policy-out", str(draft_policy),
            ]
        )
        assert r.returncode == 0, f"infer policy failed: {r.stderr}"
        r = run([str(EXE), "verify", str(snap), str(draft_policy)])
        assert r.returncode == 0, f"draft policy failed verify: {r.stdout}\n{r.stderr}"

        # 2. Verify clean synthetic snapshot with policy JSON (must pass with exit 0)
        r = run([str(EXE), "verify", str(snap), str(SYN / "policy.json")])
        assert r.returncode == 0, f"expected verify ok, got {r.returncode}: {r.stdout}\n{r.stderr}"
        data = json.loads(r.stdout)
        assert data["ok"] is True and data["violationCount"] == 0, data
        assert all(data["checks"].values()), data
        assert data["memberCount"] == 6, data
        assert set(data["adminBitRoleIds"]) == {"100000000000000002", "100000000000000003"}, data

        # 3. Fault 1: Unknown user granted privileged role (Admin) -> console_capable_members_exact fails
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "inject_fault.py"),
                "--snapshot", str(snap),
                "--out", str(faulty_unknown),
                "--user-id", "400000000000000099",
                "--role-name", "Admin",
                "--is-bot", "false",
            ]
        )
        assert r.returncode == 0, f"inject_fault unknown priv failed: {r.stderr}"
        r = run([str(EXE), "verify", str(faulty_unknown), str(SYN / "policy.json")])
        assert r.returncode == 1, f"expected exit 1 for unknown privileged user, got {r.returncode}"
        data = json.loads(r.stdout)
        assert data["ok"] is False and data["checks"]["console_capable_members_exact"] is False, data
        assert any(
            v["invariant"] == "console_capable_members_exact" and v["userId"] == "400000000000000099"
            for v in data["violations"]
        ), data

        # 4. Fault 2: Unknown user granted ADMINISTRATOR role (Owner) -> both console & admin_bit fail
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "inject_fault.py"),
                "--snapshot", str(snap),
                "--out", str(faulty_unknown_admin),
                "--user-id", "400000000000000098",
                "--role-name", "Owner",
                "--is-bot", "false",
            ]
        )
        assert r.returncode == 0, f"inject_fault unknown admin failed: {r.stderr}"
        r = run([str(EXE), "verify", str(faulty_unknown_admin), str(SYN / "policy.json")])
        assert r.returncode == 1, f"expected exit 1 for unknown admin user, got {r.returncode}"
        data = json.loads(r.stdout)
        assert data["checks"]["console_capable_members_exact"] is False, data
        assert data["checks"]["admin_bit_members_exact"] is False, data

        # 5. Fault 3: Human member granted BOT role -> bot_role_strictly_bots fails
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "inject_fault.py"),
                "--snapshot", str(snap),
                "--out", str(faulty_human_bot),
                "--user-id", "400000000000000006",
                "--role-name", "BOT",
            ]
        )
        assert r.returncode == 0, f"inject_fault human bot failed: {r.stderr}"
        r = run([str(EXE), "verify", str(faulty_human_bot), str(SYN / "policy.json")])
        assert r.returncode == 1, f"expected exit 1 for human with BOT role, got {r.returncode}"
        data = json.loads(r.stdout)
        assert data["ok"] is False and data["checks"]["bot_role_strictly_bots"] is False, data
        assert any(
            v["invariant"] == "bot_role_strictly_bots" and v["userId"] == "400000000000000006"
            for v in data["violations"]
        ), data

        # 6. Fault 4: Disposed member regranted revoked role (Admin) -> no_disposed_member_regrant fails
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "inject_fault.py"),
                "--snapshot", str(snap),
                "--out", str(faulty_regrant),
                "--user-id", "400000000000000005",
                "--role-name", "Admin",
            ]
        )
        assert r.returncode == 0, f"inject_fault regrant failed: {r.stderr}"
        r = run([str(EXE), "verify", str(faulty_regrant), str(SYN / "policy.json")])
        assert r.returncode == 1, f"expected exit 1 for disposed regrant, got {r.returncode}"
        data = json.loads(r.stdout)
        assert data["ok"] is False and data["checks"]["no_disposed_member_regrant"] is False, data
        assert any(
            v["invariant"] == "no_disposed_member_regrant"
            and v["userId"] == "400000000000000005"
            and v["roleId"] == "100000000000000004"
            for v in data["violations"]
        ), data

        # 7. Lean kernel verification of generated module (pass)
        r = run(["lake", "env", "lean", str(lean_ok)])
        assert r.returncode == 0, f"lean check failed on valid module: {r.stdout}\n{r.stderr}"

        # 8. Lean kernel verification of faulty members JSON (must fail!)
        bad_raw_members = tmp / "bad_members.json"
        raw_members = json.loads((SYN / "guild_members.json").read_text(encoding="utf-8"))
        raw_members.append(
            {
                "user": {"id": "400000000000000099", "username": "FakeIntruder", "bot": False},
                "roles": ["100000000000000004"],
                "joined_at": "2026-01-01T00:00:00Z",
            }
        )
        bad_raw_members.write_text(json.dumps(raw_members), encoding="utf-8")
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "normalize_members.py"),
                "--members", str(bad_raw_members),
                "--roles", str(SYN / "roles.json"),
                "--channels", str(SYN / "channels.json"),
                "--captured-at", "2026-01-01T00:00:00Z",
                "--policy", str(SYN / "policy.json"),
                "--emit-lean", str(lean_bad),
            ]
        )
        assert r.returncode == 0, r.stderr
        r = run(["lake", "env", "lean", str(lean_bad)])
        assert r.returncode != 0, "expected lean kernel check to fail on faulty member snapshot"

        # 9. Reject duplicate member user.id in normalizer
        dup_members = tmp / "dup_members.json"
        raw_dup = json.loads((SYN / "guild_members.json").read_text(encoding="utf-8"))
        raw_dup.append(raw_dup[0])
        dup_members.write_text(json.dumps(raw_dup), encoding="utf-8")
        r = run(
            [
                "python3",
                str(ROOT / "scripts" / "normalize_members.py"),
                "--members", str(dup_members),
                "--roles", str(SYN / "roles.json"),
                "--channels", str(SYN / "channels.json"),
                "--captured-at", "2026-01-01T00:00:00Z",
            ]
        )
        assert r.returncode != 0, "expected normalizer to reject duplicate user.id"

    print("synthetic E2E checks: ALL PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
