"""One-command release verifier for graceful-diameter-6-trees-lean4 v8.3.0.

Runs:
  1. Full repository Lean 4 audit (`audit/audit_lean.py`)
  2. Independent `lake env leanchecker` on the 4 new/updated Superdock62 modules
  3. Zero-warning strict check (`lake env lean -DwarningAsError=true`) on the 5 new/updated `.lean` files
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
SAFE_LEAN = LEAN_DIR / "safe_lean.py"
AUDIT_LEAN = REPO_ROOT / "audit" / "audit_lean.py"

LEANCHECKER_MODULES = (
    "GracefulDiam6.Superdock62TerminalCaps",
    "GracefulDiam6.Superdock62DoubleGapExt",
    "GracefulDiam6.Superdock62Stage1D",
    "GracefulDiam6.Superdock62Unified",
)

STRICT_FILES = (
    "GracefulDiam6/Superdock62TerminalCaps.lean",
    "GracefulDiam6/Superdock62DoubleGapExt.lean",
    "GracefulDiam6/Superdock62Stage1D.lean",
    "GracefulDiam6/Superdock62Unified.lean",
    "GracefulDiam6.lean",
)


def run_lean_cmd(
    cmd: list[str], *, max_mb: int, timeout: int
) -> subprocess.CompletedProcess[str]:
    windows = sys.platform == "win32"
    if windows:
        if not SAFE_LEAN.exists():
            raise RuntimeError(f"Mandatory JobObject guard missing: {SAFE_LEAN}")
        cmd = [
            sys.executable,
            str(SAFE_LEAN),
            "--max-mb",
            str(max_mb),
            "--timeout",
            str(timeout),
            "--",
            *cmd,
        ]
    return subprocess.run(
        cmd,
        timeout=None if windows else timeout,
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify v8.3.0 release package.")
    parser.add_argument("--max-mb", type=int, default=4096, help="Windows JobObject memory limit in MiB")
    parser.add_argument("--timeout", type=int, default=180, help="Per-invocation timeout in seconds")
    args = parser.parse_args()

    print("=== [1/3] Full Lean 4 Audit (audit_lean.py) ===")
    audit_proc = subprocess.run(
        [
            sys.executable,
            "-X",
            "utf8",
            "-B",
            str(AUDIT_LEAN),
            "--max-mb",
            str(args.max_mb),
            "--timeout",
            str(args.timeout),
        ],
        cwd=str(REPO_ROOT),
    )
    if audit_proc.returncode != 0:
        print(f"FAIL: audit_lean.py exited with {audit_proc.returncode}")
        return audit_proc.returncode

    print("\n=== [2/3] Independent Kernel Check (lake env leanchecker) ===")
    for mod in LEANCHECKER_MODULES:
        res = run_lean_cmd(
            ["lake", "env", "leanchecker", mod],
            max_mb=args.max_mb,
            timeout=args.timeout,
        )
        status = "OK" if res.returncode == 0 else "FAIL"
        print(f"  leanchecker {mod:42s} : {status} (exit={res.returncode})")
        if res.returncode != 0:
            if res.stdout:
                print(res.stdout)
            if res.stderr:
                print(res.stderr)
            return res.returncode

    print("\n=== [3/3] Zero-Warning Strict Check (-DwarningAsError=true) ===")
    for rel_path in STRICT_FILES:
        res = run_lean_cmd(
            ["lake", "env", "lean", "-DwarningAsError=true", rel_path],
            max_mb=args.max_mb,
            timeout=args.timeout,
        )
        status = "OK" if res.returncode == 0 else "FAIL"
        print(f"  strict lean {rel_path:46s} : {status} (exit={res.returncode})")
        if res.returncode != 0:
            if res.stdout:
                print(res.stdout)
            if res.stderr:
                print(res.stderr)
            return res.returncode

    print("\n=== RELEASE v8.3.0 VERIFICATION: PASS (all checks exited 0) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())