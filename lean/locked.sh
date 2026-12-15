#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec flock -x /tmp/math-sprint-lean-build.lock "$@"
