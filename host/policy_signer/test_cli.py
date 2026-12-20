#!/usr/bin/env python3
"""The policy signer's --send path refuses a missing --nonce before it signs, opens a serial port or
talks to an RPC node (S0b). Exit 0 iff the checks pass."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, "sign_tx.py")


def run(*args):
    # an RPC URL that nothing listens on: reaching the network would fail differently
    return subprocess.run([sys.executable, "-I", TOOL, "--rpc", "http://127.0.0.1:9", *args],
                          capture_output=True, text=True, timeout=60)


r1 = run("--send", "--dry-run", "--to", "0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC", "--value", "1")
ok1 = r1.returncode == 2 and "--nonce" in r1.stderr and "broadcast" not in r1.stdout
r2 = run("--send", "--to", "0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC", "--value", "1", "--port", "/dev/null")
ok2 = r2.returncode == 2 and "--nonce" in r2.stderr
print(f"  {'ok  ' if ok1 else 'FAIL'} --send --dry-run without --nonce: refused before signing (exit {r1.returncode})")
print(f"  {'ok  ' if ok2 else 'FAIL'} --send --port without --nonce: refused before opening the port (exit {r2.returncode})")
print("ALL PASS" if ok1 and ok2 else "FAIL")
sys.exit(0 if ok1 and ok2 else 1)
