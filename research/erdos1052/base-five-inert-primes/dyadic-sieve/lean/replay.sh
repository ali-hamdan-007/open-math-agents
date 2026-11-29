#!/usr/bin/env bash
# Usage: bash replay.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass a pinned formal-conjectures checkout}" && pwd)
oma=$(cd "${2:?pass an open-math-agents checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
oma_commit=44777e946122b39c3918cafb7ca17e07e31057e4
git -C "$oma" cat-file -e "$oma_commit^{commit}"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/OMAReductions"
cd "$fc"
lake build 'FormalConjectures.ErdosProblems.«1052»'
compiler=$(lake env which lean)
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$scratch:$paths"
for suffix in R1 R1.H2.R1 R1.H2.R1.H1.R1 R1.H2.R1.H1.R1.H3.R1; do
  original="Erdos1052.erdos_1052.$suffix"
  module="R_${original//./_}"
  git -C "$oma" show "$oma_commit:reductions/$original.lean" > "$scratch/OMAReductions/$module.lean"
  cached="$fc/.lake/build/lib/lean/OMAReductions/$module.olean"
  if [[ "${REBUILD:-0}" != 1 && -f "$cached" ]] && cmp -s "$fc/OMAReductions/$module.lean" "$scratch/OMAReductions/$module.lean"; then
    cp "$cached" "$scratch/OMAReductions/$module.olean"
    continue
  fi
  "$compiler" --root="$scratch" -o "$scratch/OMAReductions/$module.olean" "$scratch/OMAReductions/$module.lean"
done
cp "$source_dir/../../Generic.lean" "$scratch/Generic.lean"
"$compiler" --root="$scratch" -o "$scratch/Generic.olean" "$scratch/Generic.lean"
"$compiler" "$source_dir/Anchors.lean"
