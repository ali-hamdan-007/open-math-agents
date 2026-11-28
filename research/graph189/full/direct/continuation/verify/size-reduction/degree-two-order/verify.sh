#!/usr/bin/env bash
# Run inside the pinned formal-conjectures Lake environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
compile() {
  local src=$1 name
  name=$(basename "$src" .lean)
  cp "$src" "$build/$name.lean"
  lean -j1 -R "$build" -o "$build/$name.olean" "$build/$name.lean"
}
for name in DistanceLayers BipartiteStructure DegreeTwoOuter DegreeTwoAdjacent DegreeTwoNearSaturation DegreeTwoFinalBound; do
  compile "$repo/research/Graph189$name.lean"
done
full="$repo/research/graph189/full"
compile "$full/rooted/Graph189DegreeTwoRooted.lean"
for name in EccFour EccFourLayout EccFourOrder EccFourCombined; do
  compile "$full/ecc-four/Graph189$name.lean"
done
compile "$full/direct/continuation/verify/Graph189R1Metric.lean"
compile "$here/Graph189RootOverlap.lean" | tee "$build/axioms.log"
grep -Fxq "'Graph189RootOverlap.order_of_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/axioms.log"
