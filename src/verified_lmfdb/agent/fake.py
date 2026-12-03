"""A stand-in harness for tests of `verified-lmfdb agent`; it does no work.

It reads the brief on stdin, prints its argument, working directory, thread budget
and brief, then sleeps for `VERIFIED_LMFDB_FAKE_AGENT_SECONDS` (default 0) and exits
with `VERIFIED_LMFDB_FAKE_AGENT_EXIT` (default 0).
"""

import os
import sys
import time


def main() -> int:
    brief = sys.stdin.read()
    print(f"fake agent for #{sys.argv[1] if len(sys.argv) > 1 else '?'}")
    print(f"cwd: {os.getcwd()}")
    print(f"LEAN_NUM_THREADS: {os.environ.get('LEAN_NUM_THREADS')}")
    print(f"CI: {os.environ.get('CI')}")
    print("brief:")
    print(brief, flush=True)
    print("fake agent stderr", file=sys.stderr, flush=True)
    time.sleep(float(os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_SECONDS", "0")))
    return int(os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_EXIT", "0"))


if __name__ == "__main__":
    raise SystemExit(main())
