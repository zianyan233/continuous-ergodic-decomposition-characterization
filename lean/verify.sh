#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
./locked.sh bash -ec '
  export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
  lean --version
  lake env lean -DwarningAsError=true Decomposition.lean
' 2>&1 | tee "$tmp"
python3 - "$tmp" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
source = Path("Decomposition.lean").read_text()
if re.search(r"\b(sorry|admit|axiom)\b", source):
    raise SystemExit("Unexpected unfinished proof or axiom declaration")
names = re.findall(r"^#print axioms (\S+)$", source, re.M)
if len(names) < 11 or len(set(names)) != len(names):
    raise SystemExit("Incomplete audit list")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    if match is None or set(re.findall(r"[\w.]+", match[1])) - standard:
        raise SystemExit("Missing or nonstandard axiom report for " + name)
if re.search(r"/(?:Users|home)/", log):
    raise SystemExit("Local path in log")
PY
cp "$tmp" build.log
