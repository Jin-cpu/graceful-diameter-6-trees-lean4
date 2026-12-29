#!/usr/bin/env python3
"""
safe_lean.py — Windows Kernel JobObject Hard Memory & Timeout Guard
===================================================================
Zero external dependencies (pure Python stdlib `ctypes` + `kernel32.dll`).

Enforces OS-kernel-level limits on the target command and its entire descendant
process tree via Win32 Job Objects:
  - JOB_OBJECT_LIMIT_JOB_MEMORY        (default 4096 MB = 4 GB across tree)
  - JOB_OBJECT_LIMIT_PROCESS_MEMORY    (default 4096 MB per process)
  - JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE (instant tree teardown on exit/timeout)

Uses CREATE_SUSPENDED -> AssignProcessToJobObject -> ResumeThread so there is
zero race window before the process enters the Job Object. If Job Object setup
fails for any reason, the suspended process is immediately terminated and the
wrapper exits non-zero (never silently runs uncapped).

Resolves `lake`/`lean` portably on Windows by respecting existing `PATH` and
`ELAN_HOME`, then checking standard `%USERPROFILE%\\.elan\\bin`, and only
falling back to legacy elan locations if none of those contain `lake`/`lean`.
Prints `PeakJobMemoryUsed` (MB), `PeakProcessMemoryUsed` (MB), elapsed time,
and exit code to stderr.

Usage:
    python safe_lean.py [--max-mb 4096] [--timeout 180] [--cwd DIR] -- <cmd> [args...]
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Sequence

if sys.platform != "win32":
    raise SystemExit("[safe_lean] ERROR: safe_lean.py requires Windows (win32).")

# ---------------------------------------------------------------------------
# Win32 Constants
# ---------------------------------------------------------------------------
JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS = 9

JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100
JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000

CREATE_SUSPENDED = 0x00000004
CREATE_UNICODE_ENVIRONMENT = 0x00000400

WAIT_OBJECT_0 = 0x00000000
WAIT_TIMEOUT = 0x00000102
WAIT_FAILED = 0xFFFFFFFF

LEGACY_ELAN_HOMES = (Path(r"E:\.elan"),)
DEFAULT_MAX_MB = 4096
DEFAULT_TIMEOUT_SEC = 180.0

# ---------------------------------------------------------------------------
# Win32 Structures (exact 64-bit / 32-bit ABI via ctypes alignment)
# ---------------------------------------------------------------------------
SIZE_T = ctypes.c_size_t
ULONG_PTR = ctypes.c_size_t


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wt.DWORD),
        ("MinimumWorkingSetSize", SIZE_T),
        ("MaximumWorkingSetSize", SIZE_T),
        ("ActiveProcessLimit", wt.DWORD),
        ("Affinity", ULONG_PTR),
        ("PriorityClass", wt.DWORD),
        ("SchedulingClass", wt.DWORD),
    ]


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", IO_COUNTERS),
        ("ProcessMemoryLimit", SIZE_T),
        ("JobMemoryLimit", SIZE_T),
        ("PeakProcessMemoryUsed", SIZE_T),
        ("PeakJobMemoryUsed", SIZE_T),
    ]


class STARTUPINFOW(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("lpReserved", wt.LPWSTR),
        ("lpDesktop", wt.LPWSTR),
        ("lpTitle", wt.LPWSTR),
        ("dwX", wt.DWORD),
        ("dwY", wt.DWORD),
        ("dwXSize", wt.DWORD),
        ("dwYSize", wt.DWORD),
        ("dwXCountChars", wt.DWORD),
        ("dwYCountChars", wt.DWORD),
        ("dwFillAttribute", wt.DWORD),
        ("dwFlags", wt.DWORD),
        ("wShowWindow", wt.WORD),
        ("cbReserved2", wt.WORD),
        ("lpReserved2", ctypes.c_void_p),
        ("hStdInput", wt.HANDLE),
        ("hStdOutput", wt.HANDLE),
        ("hStdError", wt.HANDLE),
    ]


class PROCESS_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("hProcess", wt.HANDLE),
        ("hThread", wt.HANDLE),
        ("dwProcessId", wt.DWORD),
        ("dwThreadId", wt.DWORD),
    ]


# Verify exact 64-bit Windows ABI struct sizes
if ctypes.sizeof(ctypes.c_void_p) == 8:
    assert ctypes.sizeof(JOBOBJECT_BASIC_LIMIT_INFORMATION) == 64
    assert ctypes.sizeof(IO_COUNTERS) == 48
    assert ctypes.sizeof(JOBOBJECT_EXTENDED_LIMIT_INFORMATION) == 144

# ---------------------------------------------------------------------------
# kernel32.dll Bindings (use_last_error=True)
# ---------------------------------------------------------------------------
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
kernel32.CreateJobObjectW.restype = wt.HANDLE

kernel32.SetInformationJobObject.argtypes = [
    wt.HANDLE,
    ctypes.c_int,
    ctypes.c_void_p,
    wt.DWORD,
]
kernel32.SetInformationJobObject.restype = wt.BOOL

kernel32.QueryInformationJobObject.argtypes = [
    wt.HANDLE,
    ctypes.c_int,
    ctypes.c_void_p,
    wt.DWORD,
    ctypes.POINTER(wt.DWORD),
]
kernel32.QueryInformationJobObject.restype = wt.BOOL

kernel32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
kernel32.AssignProcessToJobObject.restype = wt.BOOL

kernel32.TerminateJobObject.argtypes = [wt.HANDLE, wt.UINT]
kernel32.TerminateJobObject.restype = wt.BOOL

kernel32.CreateProcessW.argtypes = [
    wt.LPCWSTR,
    wt.LPWSTR,
    ctypes.c_void_p,
    ctypes.c_void_p,
    wt.BOOL,
    wt.DWORD,
    ctypes.c_void_p,
    wt.LPCWSTR,
    ctypes.POINTER(STARTUPINFOW),
    ctypes.POINTER(PROCESS_INFORMATION),
]
kernel32.CreateProcessW.restype = wt.BOOL

kernel32.ResumeThread.argtypes = [wt.HANDLE]
kernel32.ResumeThread.restype = wt.DWORD

kernel32.WaitForSingleObject.argtypes = [wt.HANDLE, wt.DWORD]
kernel32.WaitForSingleObject.restype = wt.DWORD

kernel32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
kernel32.GetExitCodeProcess.restype = wt.BOOL

kernel32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
kernel32.TerminateProcess.restype = wt.BOOL

kernel32.CloseHandle.argtypes = [wt.HANDLE]
kernel32.CloseHandle.restype = wt.BOOL


# ---------------------------------------------------------------------------
# Environment & Command Helpers
# ---------------------------------------------------------------------------
def _has_lean_tool(search_path: str) -> bool:
    """Return True if `lake` or `lean` can be resolved on `search_path`."""
    return bool(shutil.which("lake", path=search_path) or shutil.which("lean", path=search_path))


def _append_unique_path(parts: list[str], directory: str) -> None:
    """Append `directory` to `parts` if not already present (case-insensitive)."""
    target = os.path.normcase(os.path.normpath(directory))
    if not any(os.path.normcase(os.path.normpath(p)) == target for p in parts):
        parts.append(directory)


def _infer_elan_home_from_path(search_path: str) -> str | None:
    """If `lake`/`lean` on `search_path` lives under `<home>/bin` with a `toolchains` dir, return `<home>`."""
    for tool in ("lake", "lean"):
        resolved = shutil.which(tool, path=search_path)
        if not resolved:
            continue
        bin_dir = Path(resolved).resolve().parent
        if bin_dir.name.lower() == "bin":
            home_dir = bin_dir.parent
            if (home_dir / "toolchains").is_dir():
                return str(home_dir)
    return None


def _build_child_env() -> tuple[dict[str, str], str]:
    """Build child environment resolving elan portably: PATH/ELAN_HOME -> ~/.elan/bin -> legacy fallbacks."""
    env = dict(os.environ)

    # Deduplicate ELAN_HOME case-insensitively while preserving any user-configured value.
    elan_home: str | None = None
    for k in list(env.keys()):
        if k.upper() == "ELAN_HOME":
            val = env.pop(k).strip()
            if val:
                elan_home = val

    # Deduplicate PATH case-insensitively.
    existing_path = ""
    for k in list(env.keys()):
        if k.upper() == "PATH":
            existing_path = env.pop(k)
    parts = [p for p in existing_path.split(";") if p]

    # 1. Respect existing PATH and ELAN_HOME if set.
    if elan_home is not None:
        env["ELAN_HOME"] = elan_home
        if not _has_lean_tool(";".join(parts)):
            elan_bin = Path(elan_home) / "bin"
            if elan_bin.is_dir() and _has_lean_tool(str(elan_bin)):
                _append_unique_path(parts, str(elan_bin))

    # 2. If still not found on PATH, check standard %USERPROFILE%\.elan\bin.
    if not _has_lean_tool(";".join(parts)):
        std_home = Path.home() / ".elan"
        std_bin = std_home / "bin"
        if std_bin.is_dir() and _has_lean_tool(str(std_bin)):
            _append_unique_path(parts, str(std_bin))
            if elan_home is None:
                elan_home = str(std_home)
                env["ELAN_HOME"] = elan_home

    # 3. Only if none of the above exist, check legacy fallback paths.
    if not _has_lean_tool(";".join(parts)):
        for legacy_home in LEGACY_ELAN_HOMES:
            legacy_bin = legacy_home / "bin"
            if legacy_bin.is_dir() and _has_lean_tool(str(legacy_bin)):
                _append_unique_path(parts, str(legacy_bin))
                if elan_home is None:
                    elan_home = str(legacy_home)
                    env["ELAN_HOME"] = elan_home
                break

    # If ELAN_HOME was unset and PATH resolved to a non-default elan tree, export its ELAN_HOME.
    new_path = ";".join(parts)
    if elan_home is None:
        inferred = _infer_elan_home_from_path(new_path)
        if inferred is not None and os.path.normcase(os.path.normpath(inferred)) != os.path.normcase(
            os.path.normpath(str(Path.home() / ".elan"))
        ):
            env["ELAN_HOME"] = inferred

    env["PATH"] = new_path
    return env, new_path


def _encode_unicode_env_block(env: dict[str, str]) -> ctypes.Array:
    """Encode environment dict into a Windows UTF-16LE double-NUL-terminated block."""
    items = sorted(env.items(), key=lambda kv: kv[0].upper())
    block = "".join(f"{k}={v}\0" for k, v in items) + "\0"
    return ctypes.create_unicode_buffer(block)


def _query_job_peaks(h_job: wt.HANDLE) -> tuple[int, int]:
    """Return (PeakJobMemoryUsed, PeakProcessMemoryUsed) in bytes."""
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    ret_len = wt.DWORD(0)
    ok = kernel32.QueryInformationJobObject(
        h_job,
        JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
        ctypes.byref(info),
        ctypes.sizeof(info),
        ctypes.byref(ret_len),
    )
    if not ok:
        return (0, 0)
    return (int(info.PeakJobMemoryUsed), int(info.PeakProcessMemoryUsed))


def run_capped(
    cmd: Sequence[str],
    max_mb: int = DEFAULT_MAX_MB,
    timeout: float = DEFAULT_TIMEOUT_SEC,
    cwd: str | None = None,
) -> int:
    """Execute `cmd` inside a hard-capped Windows Job Object. Returns child exit code."""
    if not cmd:
        print("[safe_lean] ERROR: empty command.", file=sys.stderr)
        return 2
    if max_mb <= 0:
        print(f"[safe_lean] ERROR: --max-mb must be positive (got {max_mb}).", file=sys.stderr)
        return 2
    if timeout <= 0:
        print(f"[safe_lean] ERROR: --timeout must be positive (got {timeout}).", file=sys.stderr)
        return 2

    limit_bytes = int(max_mb) * 1024 * 1024
    env, env_path = _build_child_env()

    exe_resolved = shutil.which(cmd[0], path=env_path)
    if exe_resolved is None:
        print(f"[safe_lean] ERROR: executable not found in PATH: {cmd[0]!r}", file=sys.stderr)
        return 127

    resolved_cmd = [exe_resolved, *cmd[1:]]
    cmdline_str = subprocess.list2cmdline(resolved_cmd)
    cmdline_buf = ctypes.create_unicode_buffer(cmdline_str)
    env_buf = _encode_unicode_env_block(env)

    # 1. Create and configure the Job Object BEFORE launching any process.
    h_job = kernel32.CreateJobObjectW(None, None)
    if not h_job:
        err = ctypes.get_last_error()
        print(f"[safe_lean] ERROR: CreateJobObjectW failed (winerr={err}).", file=sys.stderr)
        return 126

    pi = PROCESS_INFORMATION()
    h_proc = None
    h_thread = None
    timed_out = False
    interrupted = False
    start = time.monotonic()

    try:
        limits = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        limits.BasicLimitInformation.LimitFlags = (
            JOB_OBJECT_LIMIT_JOB_MEMORY
            | JOB_OBJECT_LIMIT_PROCESS_MEMORY
            | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        )
        limits.ProcessMemoryLimit = limit_bytes
        limits.JobMemoryLimit = limit_bytes

        if not kernel32.SetInformationJobObject(
            h_job,
            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
            ctypes.byref(limits),
            ctypes.sizeof(limits),
        ):
            err = ctypes.get_last_error()
            print(
                f"[safe_lean] ERROR: SetInformationJobObject failed (winerr={err}). Refusing to run uncapped.",
                file=sys.stderr,
            )
            return 126

        # 2. Launch child process CREATE_SUSPENDED (zero race window).
        si = STARTUPINFOW()
        si.cb = ctypes.sizeof(si)
        creation_flags = CREATE_SUSPENDED | CREATE_UNICODE_ENVIRONMENT

        ok = kernel32.CreateProcessW(
            exe_resolved,
            cmdline_buf,
            None,
            None,
            True,  # bInheritHandles: inherit stdin/stdout/stderr pipes cleanly
            creation_flags,
            ctypes.byref(env_buf),
            cwd,
            ctypes.byref(si),
            ctypes.byref(pi),
        )
        if not ok:
            err = ctypes.get_last_error()
            print(
                f"[safe_lean] ERROR: CreateProcessW failed for {exe_resolved!r} (winerr={err}).",
                file=sys.stderr,
            )
            return 126

        h_proc = pi.hProcess
        h_thread = pi.hThread

        # 3. Assign suspended process to Job Object BEFORE resuming its main thread.
        if not kernel32.AssignProcessToJobObject(h_job, h_proc):
            err = ctypes.get_last_error()
            kernel32.TerminateProcess(h_proc, 126)
            print(
                f"[safe_lean] ERROR: AssignProcessToJobObject failed (winerr={err}). Process terminated.",
                file=sys.stderr,
            )
            return 126

        # 4. Resume main thread now that kernel limits are active.
        if kernel32.ResumeThread(h_thread) == 0xFFFFFFFF:
            err = ctypes.get_last_error()
            kernel32.TerminateJobObject(h_job, 126)
            print(
                f"[safe_lean] ERROR: ResumeThread failed (winerr={err}). Job terminated.",
                file=sys.stderr,
            )
            return 126

        # 5. Wait for completion with hard timeout enforcement.
        deadline = start + float(timeout)
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                timed_out = True
                kernel32.TerminateJobObject(h_job, 124)
                kernel32.WaitForSingleObject(h_proc, 5000)
                break
            slice_ms = min(200, max(1, int(remaining * 1000)))
            try:
                rc = kernel32.WaitForSingleObject(h_proc, slice_ms)
            except KeyboardInterrupt:
                interrupted = True
                kernel32.TerminateJobObject(h_job, 130)
                kernel32.WaitForSingleObject(h_proc, 5000)
                break
            if rc == WAIT_OBJECT_0:
                break
            if rc == WAIT_TIMEOUT:
                continue
            err = ctypes.get_last_error()
            kernel32.TerminateJobObject(h_job, 125)
            print(
                f"[safe_lean] ERROR: WaitForSingleObject failed (rc={rc}, winerr={err}).",
                file=sys.stderr,
            )
            return 125

        elapsed = time.monotonic() - start
        peak_job_b, peak_proc_b = _query_job_peaks(h_job)
        peak_job_mb = peak_job_b / (1024.0 * 1024.0)
        peak_proc_mb = peak_proc_b / (1024.0 * 1024.0)

        if timed_out:
            exit_code = 124
            status = "TIMEOUT"
        elif interrupted:
            exit_code = 130
            status = "INTERRUPTED"
        else:
            raw_code = wt.DWORD(0)
            if not kernel32.GetExitCodeProcess(h_proc, ctypes.byref(raw_code)):
                exit_code = 1
            else:
                exit_code = int(raw_code.value)
            status = "OK" if exit_code == 0 else "NONZERO"

        # Terminate any lingering descendant processes before closing job handle
        kernel32.TerminateJobObject(h_job, exit_code & 0xFFFFFFFF)

        code_fmt = f"{exit_code} (0x{exit_code:08X})" if exit_code >= 0x80000000 else str(exit_code)
        print(
            f"[safe_lean] status={status} exit={code_fmt} elapsed={elapsed:.2f}s "
            f"PeakJobMemoryUsed={peak_job_mb:.2f}MB PeakProcessMemoryUsed={peak_proc_mb:.2f}MB "
            f"limit={max_mb}MB",
            file=sys.stderr,
            flush=True,
        )
        return exit_code
    finally:
        if h_thread:
            kernel32.CloseHandle(h_thread)
        if h_proc:
            kernel32.CloseHandle(h_proc)
        if h_job:
            kernel32.CloseHandle(h_job)


def _parse_args(argv: Sequence[str]) -> tuple[int, float, str | None, list[str]]:
    max_mb = DEFAULT_MAX_MB
    timeout = float(DEFAULT_TIMEOUT_SEC)
    cwd: str | None = None
    i = 0
    n = len(argv)
    while i < n:
        arg = argv[i]
        if arg == "--":
            i += 1
            break
        if arg in ("-h", "--help"):
            print(
                "Usage: python safe_lean.py [--max-mb 4096] [--timeout 180] [--cwd DIR] [--] <cmd> [args...]"
            )
            raise SystemExit(0)
        if arg == "--max-mb":
            if i + 1 >= n:
                raise SystemExit("[safe_lean] ERROR: --max-mb requires an integer argument.")
            max_mb = int(argv[i + 1])
            i += 2
            continue
        if arg.startswith("--max-mb="):
            max_mb = int(arg.split("=", 1)[1])
            i += 1
            continue
        if arg == "--timeout":
            if i + 1 >= n:
                raise SystemExit("[safe_lean] ERROR: --timeout requires a numeric argument.")
            timeout = float(argv[i + 1])
            i += 2
            continue
        if arg.startswith("--timeout="):
            timeout = float(arg.split("=", 1)[1])
            i += 1
            continue
        if arg == "--cwd":
            if i + 1 >= n:
                raise SystemExit("[safe_lean] ERROR: --cwd requires a directory argument.")
            cwd = argv[i + 1]
            i += 2
            continue
        if arg.startswith("--cwd="):
            cwd = arg.split("=", 1)[1]
            i += 1
            continue
        if arg.startswith("-"):
            raise SystemExit(f"[safe_lean] ERROR: unknown wrapper option {arg!r} (use `--` before command).")
        break
    cmd = list(argv[i:])
    if not cmd:
        raise SystemExit(
            "[safe_lean] ERROR: missing command. Usage: python safe_lean.py [--max-mb 4096] [--timeout 180] -- <cmd> [args...]"
        )
    return max_mb, timeout, cwd, cmd


def main() -> int:
    max_mb, timeout, cwd, cmd = _parse_args(sys.argv[1:])
    return run_capped(cmd=cmd, max_mb=max_mb, timeout=timeout, cwd=cwd)


if __name__ == "__main__":
    raise SystemExit(main())
