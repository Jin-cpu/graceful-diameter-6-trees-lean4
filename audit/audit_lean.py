"""Build the Lean library and check its exported theorems and witness suites.

  - On Windows, guard every Lean/Lake call with safe_lean.py (JobObject).
  - On other platforms, use the installed toolchain with a per-call timeout.
  - Single-module `lake build <Mod>` checks (never washes `.olean` cache, never runs `lake clean`)
  - Feed `#print axioms` directly to Lean via stdin.
  - Comment-aware lexical scan for banned escape hatches (`sorry`, `admit`, `axiom`,
    `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `ofReduceBool`,
    `trustCompiler`, `dbg_trace`, linter/warning weakening)
"""

from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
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
    max_mb: int = 4096,
    timeout: int = 180,
    source: str | None = None,
) -> subprocess.CompletedProcess[str]:
    windows = sys.platform == 'win32'
    if windows:
        if not SAFE_LEAN.exists():
            raise RuntimeError(f"Mandatory JobObject guard missing: {SAFE_LEAN}")
        cmd = [sys.executable, str(SAFE_LEAN), '--max-mb', str(max_mb),
               '--timeout', str(timeout), '--', *cmd]
    return subprocess.run(
        cmd,
        timeout=None if windows else timeout,
        input=source,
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modules", nargs="*", default=None, help="Specific module names to audit")
    parser.add_argument("--max-mb", type=int, default=4096, help="Windows JobObject RAM limit in MB")
    parser.add_argument("--timeout", type=int, default=180, help="Hard timeout in seconds per call")
    args = parser.parse_args()

    print("=" * 78)
    print(f"LEAN 4 AUDIT (platform={sys.platform}, timeout={args.timeout}s per call)")
    print("=" * 78)

    vproc = run_safe_lean(["lean", "--version"], max_mb=args.max_mb, timeout=30)
    print(f"Toolchain: {vproc.stdout.strip()}")
    if vproc.returncode != 0:
        print("ERROR running lean --version:", vproc.stderr)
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
    witnesses = [] if args.modules else [AUDIT_DIR / name for name in (
        '_lean_nonvacuity_test.lean', 'extension_witnesses.lean', 'superdock62_mixed_witnesses.lean')]
    for mod_name, path in modules + [(p.name, p) for p in witnesses]:
        hits = scan_banned_tokens(path)
        status = "CLEAN" if not hits else f"FAILED ({len(hits)} hits)"
        print(f"  {mod_name:40s}: {status}")
        for ln, lbl, snip in hits:
            print(f"    [ERROR] L{ln}: {lbl} -> {snip}")
            total_banned += 1

    # Build dependencies first to avoid large parallel builds on a fresh checkout.
    print("\n[3/4] Single-module `lake build` verification:")
    build_fail = 0
    build_warn_total = 0
    by_name = {m[0]: m for m in mod_theorems}
    graph = TopologicalSorter()
    for name, path in modules:
        imports = re.findall(r'^import\s+([\w.]+)', path.read_text(encoding='utf-8'), re.M)
        graph.add(name, *(dep for dep in imports if dep in by_name))
    ordered_mods = [by_name[name] for name in graph.static_order()]
    for mod_name, _, _ in ordered_mods:
        bproc = run_safe_lean(["lake", "build", mod_name], max_mb=args.max_mb, timeout=args.timeout)
        combined = (bproc.stdout + "\n" + bproc.stderr).strip()
        warns = [ln for ln in combined.splitlines() if ln.lower().startswith("warning:")]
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

    lean_mem = str(max(2048, args.max_mb - 512))
    for path in witnesses:
        proc = run_safe_lean(['lake', 'env', 'lean', '-M', lean_mem, '-j', '1', str(path)],
                             max_mb=args.max_mb, timeout=args.timeout)
        print(f"  {path.name}: exit={proc.returncode}")
        print(proc.stdout)
        if proc.returncode:
            print(proc.stderr)
            build_fail += 1

    print(f"\n[4/4] `#print axioms` audit ({total_theorems} exported theorems):")
    axiom_errors: list[str] = []
    checked_total = 0
    used_axioms: set[str] = set()
    names = [t for _, _, thms in ordered_mods for t in thms]
    imports = list(by_name) if args.modules else ['GracefulDiam6']
    source = ''.join(f'import {name}\n' for name in imports)
    source += ''.join(f'#print axioms {name}\n' for name in names)
    aproc = run_safe_lean(['lake', 'env', 'lean', '-M', lean_mem, '-j', '1', '--stdin'],
                          source=source, max_mb=args.max_mb, timeout=args.timeout)
    if aproc.returncode:
        axiom_errors.append(f'Lean failed ({aproc.returncode}): {aproc.stderr[:500]}')
    seen = set()
    # Long lists wrap after commas in Lean's pretty printer.
    output = re.sub(r',\s*\n\s*(?=[\w.]+[,\]])', ', ', aproc.stdout)
    for line in output.splitlines():
        match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line.strip())
        if not match:
            axiom_errors.append(f'Unexpected output: {line}')
            continue
        checked_total += 1
        name, deps = match.groups()
        seen.add(name)
        axioms = {a.strip() for a in (deps or '').split(',') if a.strip()}
        used_axioms.update(axioms)
        if axioms - ALLOWED_AXIOMS:
            axiom_errors.append(f'{name}: disallowed axioms {axioms - ALLOWED_AXIOMS}')
    if seen != set(names) or len(seen) != total_theorems or checked_total != total_theorems:
        axiom_errors.append(f'Missing, unexpected or duplicate reports: {sorted(seen ^ set(names))[:10]}')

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
