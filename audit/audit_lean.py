"""Independent, zero-trust Lean 4 formal verification auditor for @verifier.

Owned exclusively by @verifier (writes scratch axiom-check files ONLY inside `audit/`).
Strictly complies with the 2.5 GB Windows Kernel JobObject safety guard:
  - EVERY `lean` / `lake` call goes through `python lean/safe_lean.py --max-mb 2560 --timeout 180 -- ...`
  - Single-module `lake build <Mod>` checks (never washes `.olean` cache, never runs `lake clean`)
  - Per-module `#print axioms` audit via `lake env lean -M 2048 -j 1` to keep peak RAM low
  - Comment-aware lexical scan for banned escape hatches (`sorry`, `admit`, `axiom`,
    `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `ofReduceBool`,
    `trustCompiler`, `dbg_trace`, linter/warning weakening)
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
SAFE_LEAN = LEAN_DIR / "safe_lean.py"
AUDIT_DIR = REPO_ROOT / "audit"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

BANNED_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[.*extern", "extern attribute"),
    (r"\bpartial\s+def\b", "partial def"),
    (r"\bofReduceBool\b", "Lean.ofReduceBool"),
    (r"\btrustCompiler\b", "Lean.trustCompiler"),
    (r"\bdbg_trace\b", "dbg_trace"),
    (r"\bset_option\s+warningAsError\s+false\b", "weakened warningAsError"),
    (r"\bset_option\s+linter\.", "disabled linter"),
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested Lean block comments `/- ... -/`, line comments `-- ...`, and string literals,
    preserving exact newline positions for accurate line reporting."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def run_safe_lean(
    cmd: list[str],
    *,
    max_mb: int = 2560,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    """Run any lean/lake command strictly inside `safe_lean.py` JobObject guard."""
    if not SAFE_LEAN.exists():
        raise RuntimeError(f"Mandatory JobObject guard missing: {SAFE_LEAN}")
    full_cmd = [
        sys.executable,
        str(SAFE_LEAN),
        "--max-mb",
        str(max_mb),
        "--timeout",
        str(timeout),
        "--",
    ] + cmd
    return subprocess.run(
        full_cmd,
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def discover_lean_modules(explicit: list[str] | None = None) -> list[tuple[str, Path]]:
    """Discover `.lean` source files under `lean/` (excluding `.lake/`)."""
    files: list[tuple[str, Path]] = []
    for p in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(LEAN_DIR).with_suffix("")
        mod_name = ".".join(rel.parts)
        if explicit is None or mod_name in explicit:
            files.append((mod_name, p))
    return files


def extract_exported_theorems(path: Path) -> list[str]:
    """Extract all non-private `theorem` declarations (tracking `namespace` nesting)."""
    code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    ns_stack: list[str] = []
    theorems: list[str] = []
    for raw_line in code.splitlines():
        line = raw_line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_end:
            if ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            continue
        if re.match(r"^private\s+", line):
            continue
        m_thm = re.match(
            r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?theorem\s+([A-Za-z0-9_.']+)",
            line,
        )
        if m_thm:
            name = m_thm.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else name
            theorems.append(full)
    return theorems


def scan_banned_tokens(path: Path) -> list[tuple[int, str, str]]:
    """Return list of `(line_no, label, snippet)` for any banned token in Lean code."""
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    code_lines = strip_lean_comments_and_strings("\n".join(raw_lines)).splitlines()
    hits: list[tuple[int, str, str]] = []
    for idx, cline in enumerate(code_lines, 1):
        for pat, label in BANNED_PATTERNS:
            if re.search(pat, cline):
                hits.append((idx, label, raw_lines[idx - 1].strip()[:120]))
    return hits


def extract_peak_mem(stderr: str) -> str:
    for line in reversed(stderr.splitlines()):
        if "PeakJobMemoryUsed" in line or "peak" in line.lower():
            return line.strip()
    return ""


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent JobObject-guarded Lean 4 verifier audit")
    parser.add_argument("--modules", nargs="*", default=None, help="Specific module names to audit")
    parser.add_argument("--max-mb", type=int, default=2560, help="Hard JobObject RAM limit in MB")
    parser.add_argument("--timeout", type=int, default=180, help="Hard timeout in seconds per call")
    args = parser.parse_args()

    print("=" * 78)
    print(f"INDEPENDENT ZERO-TRUST LEAN 4 AUDIT (JobObject cap={args.max_mb} MB, timeout={args.timeout}s)")
    print("=" * 78)

    vproc = run_safe_lean(["lean", "--version"], max_mb=args.max_mb, timeout=30)
    print(f"Toolchain: {vproc.stdout.strip()}")
    if vproc.returncode != 0:
        print("ERROR running lean --version via safe_lean.py:", vproc.stderr)
        return 2

    # 1. File inventory & SHA-256
    print("\n[1/4] Project Files & SHA-256 Digests:")
    for cfg in (LEAN_DIR / "lean-toolchain", LEAN_DIR / "lakefile.toml", SAFE_LEAN):
        if cfg.exists():
            h = hashlib.sha256(cfg.read_bytes()).hexdigest()[:16]
            print(f"  {cfg.name:40s} len={cfg.stat().st_size:7d}  sha256={h}")

    modules = discover_lean_modules(args.modules)
    if not modules:
        print("ERROR: No Lean modules discovered!")
        return 2

    mod_theorems: list[tuple[str, Path, list[str]]] = []
    total_theorems = 0
    total_lines = 0
    for mod_name, path in modules:
        h = hashlib.sha256(path.read_bytes()).hexdigest()[:16]
        n_lines = len(path.read_text(encoding="utf-8").splitlines())
        total_lines += n_lines
        thms = extract_exported_theorems(path)
        total_theorems += len(thms)
        mod_theorems.append((mod_name, path, thms))
        print(f"  {mod_name:40s} lines={n_lines:5d}  thms={len(thms):3d}  sha256={h}")
    print(f"  TOTAL: {len(modules)} module(s), {total_lines:,} lines, {total_theorems} exported theorems")

    # 2. Banned token scan
    print("\n[2/4] Comment-Aware Banned Escape-Hatch Scan:")
    total_banned = 0
    for mod_name, path, _ in mod_theorems:
        hits = scan_banned_tokens(path)
        status = "CLEAN" if not hits else f"FAILED ({len(hits)} hits)"
        print(f"  {mod_name:40s}: {status}")
        for ln, lbl, snip in hits:
            print(f"    [ERROR] L{ln}: {lbl} -> {snip}")
            total_banned += 1

    # 3. Single-module `lake build <Mod>` verification (strictly via safe_lean.py)
    print("\n[3/4] Independent Single-Module `lake build` Verification (via safe_lean.py):")
    build_fail = 0
    build_warn_total = 0
    # Put root `GracefulDiam6` last so leaf modules verify first
    ordered_mods = [m for m in mod_theorems if m[0] != "GracefulDiam6"] + [
        m for m in mod_theorems if m[0] == "GracefulDiam6"
    ]
    for mod_name, _, _ in ordered_mods:
        bproc = run_safe_lean(["lake", "build", mod_name], max_mb=args.max_mb, timeout=args.timeout)
        combined = (bproc.stdout + "\n" + bproc.stderr).strip()
        warns = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]
        errs = [ln for ln in combined.splitlines() if "error:" in ln.lower()]
        peak = extract_peak_mem(bproc.stderr)
        status = "OK" if (bproc.returncode == 0 and not errs) else "FAIL"
        print(f"  {mod_name:40s}: {status} (exit={bproc.returncode}, warns={len(warns)})  {peak}")
        if bproc.returncode != 0 or errs:
            build_fail += 1
            print(combined[:2000])
        elif warns:
            build_warn_total += len(warns)
            for w in warns[:5]:
                print(f"    [WARN] {w}")

    # 4. Per-module `#print axioms` audit via `lake env lean -M 2048 -j 1` (strictly via safe_lean.py)
    print(f"\n[4/4] Independent Per-Module `#print axioms` Audit ({total_theorems} exported theorems):")
    axiom_errors: list[str] = []
    checked_total = 0
    used_axioms: set[str] = set()
    check_file = AUDIT_DIR / "_lean_axiom_audit.lean"

    for mod_name, _, thms in ordered_mods:
        if not thms:
            # Still verify module imports cleanly if it's root aggregator like GracefulDiam6
            check_file.write_text(f"import {mod_name}\n", encoding="utf-8")
            aproc = run_safe_lean(
                ["lake", "env", "lean", "-M", "2048", "-j", "1", str(check_file)],
                max_mb=args.max_mb,
                timeout=args.timeout,
            )
            peak = extract_peak_mem(aproc.stderr)
            print(f"  {mod_name:40s}: import check exit={aproc.returncode} (0 own thms)  {peak}")
            if aproc.returncode != 0:
                axiom_errors.append(f"Import check failed for {mod_name}: {aproc.stdout[:400]} {aproc.stderr[:400]}")
            continue

        lines = [f"import {mod_name}", ""] + [f"#print axioms {t}" for t in thms]
        check_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        aproc = run_safe_lean(
            ["lake", "env", "lean", "-M", "2048", "-j", "1", str(check_file)],
            max_mb=args.max_mb,
            timeout=args.timeout,
        )
        peak = extract_peak_mem(aproc.stderr)
        mod_checked = 0
        mod_axioms: set[str] = set()
        if aproc.returncode != 0:
            axiom_errors.append(
                f"{mod_name}: lake env lean failed (exit={aproc.returncode}): "
                f"{aproc.stdout[:400]} {aproc.stderr[:400]}"
            )
        else:
            for line in aproc.stdout.splitlines():
                s = line.strip()
                if not s:
                    continue
                if re.match(r"^'([^']+)' does not depend on any axioms$", s):
                    mod_checked += 1
                    continue
                m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
                if m_dep:
                    mod_checked += 1
                    thm_name = m_dep.group(1)
                    axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
                    for a in axs:
                        mod_axioms.add(a)
                        used_axioms.add(a)
                        if a not in ALLOWED_AXIOMS:
                            axiom_errors.append(f"DISALLOWED AXIOM '{a}' in '{thm_name}' ({mod_name})")
                    continue
                if "error:" in s.lower() or "warning:" in s.lower():
                    axiom_errors.append(f"{mod_name} unexpected output: {s}")
            if mod_checked != len(thms):
                axiom_errors.append(
                    f"{mod_name}: parsed {mod_checked}/{len(thms)} theorem axiom reports"
                )
        checked_total += mod_checked
        print(f"  {mod_name:40s}: {mod_checked:3d}/{len(thms):3d} clean | axioms={sorted(mod_axioms)}  {peak}")

    print(f"\n  TOTAL axiom reports parsed : {checked_total}/{total_theorems}")
    print(f"  Distinct axioms observed   : {sorted(used_axioms)}")
    print(f"  Disallowed/axiom errors    : {len(axiom_errors)}")
    print(f"  Build warnings total       : {build_warn_total}")
    for e in axiom_errors[:20]:
        print(f"    [ERROR] {e}")

    ok = (
        total_banned == 0
        and build_fail == 0
        and len(axiom_errors) == 0
    )
    print("\n" + "=" * 78)
    print("LEAN 4 AUDIT VERDICT:", "PASS" if ok else "FAIL")
    print("=" * 78)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
