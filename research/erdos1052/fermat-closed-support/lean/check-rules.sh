#!/usr/bin/env bash
# Run inside a pinned mathlib environment: lake env bash path/to/check-rules.sh
set -euo pipefail
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
for module in Next Candidates PrimeFilter Groups Lookup Pure Leaf RemainingReplay NodeBound ConcreteNode StateMass Traversal RowUnique Replay FirstLeaf NoFive FiveWithoutSeven FiveSeven TernaryCost FastPure Sparse FastReplay SparseFast ReplayChunks; do
  lean -o "$build_dir/$module.olean" "$module.lean"
done

if [[ -n "${ROOT_MEMORY_MIB:-}" ]]; then
  cat > "$build_dir/Root.lean" <<'LEAN'
import SparseFast
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fermatSupportBoundedExclusion : FermatEnum.BoundedH2 := by
  apply FermatEnum.boundedH2_of_sparseRun 110
  decide +kernel
#print axioms fermatSupportBoundedExclusion
LEAN
  timeout 1800 lean -M "$ROOT_MEMORY_MIB" "$build_dir/Root.lean"
fi
