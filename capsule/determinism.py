"""Bit-for-bit determinism check: run the capsule in separate processes with different hash seeds
and working directories, then compare SHA-256 digests of every output file."""

import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SEEDS = ["0", "1", "424242"]
FILES = ["csl.jsonl", "results.json", "manifest.json"]


def digest(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def main(argv):
    out_root = argv[1]
    extra = argv[2:]
    runs = []
    for i, seed in enumerate(SEEDS):
        out = os.path.join(out_root, "run%d" % (i + 1))
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE="1")
        cwd = out_root if i % 2 == 0 else "/"
        os.makedirs(out_root, exist_ok=True)
        cmd = [sys.executable, os.path.join(HERE, "run.py"), out] + extra
        proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            sys.stderr.write(proc.stderr)
            return 1
        runs.append({"seed": seed, "cwd": cwd, "out": out,
                     "digests": {f: digest(os.path.join(out, f)) for f in FILES},
                     "stdout_sha256": hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()})
    ref = runs[0]
    identical = all(r["digests"] == ref["digests"] and r["stdout_sha256"] == ref["stdout_sha256"] for r in runs)
    report = {"identical": identical, "runs": runs}
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0 if identical else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
