#!/usr/bin/env bash
# Run inside a pinned mathlib environment: lake env bash path/to/check-rules.sh
set -euo pipefail
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
for module in Next Candidates PrimeFilter Groups Lookup Pure Leaf RemainingReplay NodeBound ConcreteNode StateMass Traversal RowUnique Replay FirstLeaf NoFive TernaryCost; do
  lean -o "$build_dir/$module.olean" "$module.lean"
done
