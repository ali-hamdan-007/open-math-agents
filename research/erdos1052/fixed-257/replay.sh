#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
fc=${ERDOS1052_PROJECT:-$here/../fc1052}
lean=${ERDOS1052_LEAN:-$here/../lean1052-runtime/bin/lean}
export LEAN_PATH="$fc/.lake/build/lib/lean"
for p in "$fc"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
"$lean" --version
"$lean" --root="$here" -j2 "$here/ExponentObstruction.lean"
