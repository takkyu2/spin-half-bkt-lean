#!/usr/bin/env bash
# Run the installed Lean kernel and the verified con-ron checker.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export GIT_OPTIONAL_LOCKS=0
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset LEAN_PATH LEAN_SRC_PATH
root=$(pwd -P)
kernel=/opt/palomar/bin/con-ron
test -x "$kernel"
test "$(uname -s)" = Linux
command -v bwrap
bwrap --version
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
config="$temp/config.json"
trap 'rm -f -- "$config"; rmdir "$temp" 2>/dev/null || true' EXIT

python3 -B - "$config" "$kernel" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

from scripts.check import AX, TARGETS, load_json

cfg = load_json("comparator.json")
expected = dict(challenge_module="Challenge", solution_module="Solution",
                theorem_names=TARGETS, permitted_axioms=AX)
if cfg != expected:
    raise SystemExit("Unexpected submitted configuration")
toolchain = Path("lean-toolchain").read_text(encoding="utf-8").strip()
if toolchain != "leanprover/lean4:v4.36.0":
    raise SystemExit("Unexpected toolchain")
revisions = load_json("/opt/palomar/PalomarSubmission/checker-revisions.json")
checker = revisions["checkers"][toolchain]
exe = Path(sys.argv[2])
sha = hashlib.sha256(exe.read_bytes()).hexdigest()
if sha != checker["binary_sha256"]["con-ron"]:
    raise SystemExit("Unexpected checker hash")
print(toolchain, "checker release", checker["release_tag"], "sha256", sha)
cfg["external_kernels"] = {"con-ron": [str(exe), "--jobs=2", "--verified"]}
with open(sys.argv[1], "x", encoding="utf-8") as out:
    json.dump(cfg, out, indent=2)
print("External kernel", *cfg["external_kernels"]["con-ron"])
print("Builtin kernel", "Lean default")
PY

# Lake's internal bubblewrap clears the environment. Keep the entire process tree
# on at most two allowed CPUs, including both of the verified checker's workers.
cpus=$(python3 -B -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[:2])))')
taskset --cpu-list "$cpus" nice -n 10 lake comparator --config "$config"
