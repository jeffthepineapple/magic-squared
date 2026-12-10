#!/usr/bin/env python3
"""Safe Lean 4 file checker with a shared flock slot pool, zero-sorry guard, and memory cap.

All swarm workers share one machine (16 cores / 30 GB), so every Lean process must go through
this script (or build_module.py), which queues on NUM_SLOTS global /tmp flock slots.
"""

import argparse
import fcntl
import os
import re
import resource
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# Workspace-local toolchain (hardlinked copy of ~/.elan/toolchains/leanprover--lean4---v4.16.0) so
# sandboxed agents can run Lean; fall back to elan if it is missing.
_LOCAL_BIN = os.path.join(ROOT, ".toolchain", "lean4", "bin")
ELAN_BIN = _LOCAL_BIN if os.path.exists(os.path.join(_LOCAL_BIN, "lake")) else "/home/dill/.elan/bin"
NUM_SLOTS = 8
LOCK_PATHS = [f"/tmp/magic_squared_lean_slot{i}.lock" for i in range(NUM_SLOTS)]
# Do not start a new Lean process unless at least this much RAM is available (swap is tiny).
MIN_AVAILABLE_MB = 3000


def mem_available_mb() -> int:
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) // 1024
    except OSError:
        pass
    return 1 << 30


def strip_lean_comments(source: str) -> str:
    """Strip Lean 4 line comments (--) and nested block comments (/- ... -/)."""
    out = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def find_forbidden_tokens(source: str) -> list[str]:
    cleaned = strip_lean_comments(source)
    hits = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for tok in ("sorry", "admit"):
            if re.search(rf"\b{tok}\b", line):
                hits.append(f"line {lineno}: forbidden '{tok}' token")
    return hits


def acquire_slot():
    """Acquire one of NUM_SLOTS concurrent Lean slots via non-blocking flock poll."""
    while True:
        if mem_available_mb() < MIN_AVAILABLE_MB:
            time.sleep(1.0)
            continue
        for lp in LOCK_PATHS:
            fd = os.open(lp, os.O_CREAT | os.O_RDWR, 0o666)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return fd
            except BlockingIOError:
                os.close(fd)
        time.sleep(0.25)


def release_slot(fd):
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)


def lean_env():
    env = os.environ.copy()
    env["PATH"] = f"{ELAN_BIN}:{env.get('PATH', '')}"
    return env


def child_maxrss_mb() -> int:
    return int(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024)


def check_file(path: str, allow_sorry: bool = False, mem_mb: int = 1800,
               timeout_s: int = 600) -> tuple[bool, str, float]:
    abs_path = os.path.abspath(path)
    if not os.path.exists(abs_path):
        return False, f"File not found: {abs_path}", 0.0

    with open(abs_path, "r", encoding="utf-8") as f:
        src = f.read()

    if not allow_sorry:
        hits = find_forbidden_tokens(src)
        if hits:
            return False, "Zero-sorry check failed:\n  " + "\n  ".join(hits), 0.0

    env = lean_env()

    lake_bin = os.path.join(ELAN_BIN, "lake")
    cmd = [lake_bin, "env", "lean", f"-M{mem_mb}", abs_path]

    tq = time.monotonic()
    fd = acquire_slot()
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True, cwd=ROOT, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        release_slot(fd)
        return False, f"Lean timed out after {timeout_s}s (slot released). Split the proof or reduce search.", float(timeout_s)
    else:
        release_slot(fd)
    elapsed = time.monotonic() - t0
    queued = t0 - tq
    if queued > 1.0:
        print(f"(waited {queued:.1f}s for a shared Lean slot)")

    combined = "\n".join(x for x in (proc.stdout.strip(), proc.stderr.strip()) if x)
    stats = f"{elapsed:.2f}s, peak RSS {child_maxrss_mb()} MB"
    if proc.returncode != 0:
        return False, f"Lean failed (rc={proc.returncode}) in {stats}:\n{combined}", elapsed
    if not allow_sorry and "uses 'sorry'" in combined:
        return False, f"Lean reported sorry usage:\n{combined}", elapsed
    return True, f"OK ({stats}){(': ' + combined) if combined else ''}", elapsed


def main() -> int:
    parser = argparse.ArgumentParser(description="Check Lean 4 files with memory & zero-sorry guards")
    parser.add_argument("files", nargs="+", help="Lean file paths to verify")
    parser.add_argument("--allow-sorry", action="store_true", help="Allow sorry/admit (not for canonical files)")
    parser.add_argument("--mem-mb", type=int, default=1800, help="Lean memory limit per process in MB")
    args = parser.parse_args()

    all_ok = True
    for fp in args.files:
        ok, msg, _ = check_file(fp, allow_sorry=args.allow_sorry, mem_mb=args.mem_mb)
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {fp} -> {msg}")
        if not ok:
            all_ok = False
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
