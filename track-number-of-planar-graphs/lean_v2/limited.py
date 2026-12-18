#!/usr/bin/env python3
"""Run a Track180 build, audit or selective cache fetch with Linux resource limits."""

import argparse
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


COMMANDS = {
    "build": ["lake", "build"],
    "check": ["lake", "env", "lean", "Check.lean"],
    "cache": ["./get-cache.sh"],
}
MIB = 1024**2


def group_rss(group):
    """Return the summed resident pages of processes in the new process group."""
    pages = 0
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            # Fields after the parenthesized process name start at field 3.
            fields = stat.read_bytes().rsplit(b")", 1)[1].split()
            if int(fields[2]) == group:
                pages += int(fields[21])
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return pages * os.sysconf("SC_PAGE_SIZE")


def run(command, limit):
    proc = subprocess.Popen(command, cwd=Path(__file__).resolve().parent,
                            start_new_session=True)
    peak = 0
    try:
        while proc.poll() is None:
            rss = group_rss(proc.pid)
            peak = max(peak, rss)
            if rss > limit:
                print("Stopping Lake because the RSS limit was exceeded", file=sys.stderr)
                return 1
            time.sleep(0.1)
        return proc.returncode
    finally:
        if proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            except ProcessLookupError:
                pass
        print(f"Peak sampled aggregate RSS {peak // MIB} MiB", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=COMMANDS)
    parser.add_argument("--mib", type=int, default=5120, help="aggregate RSS threshold in MiB")
    args = parser.parse_args()
    if args.mib <= 0 or not Path("/proc/self/stat").is_file() or not sys.platform.startswith("linux"):
        parser.error("This helper requires Linux with /proc and a positive memory limit")
    os.environ.update(LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
    os.nice(10)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    return run(COMMANDS[args.action], args.mib * MIB)


if __name__ == "__main__":
    sys.exit(main())
