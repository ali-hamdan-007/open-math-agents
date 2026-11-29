#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout after building the upstream parent.
set -euo pipefail
audit_dir=$(cd "$(dirname "$0")" && pwd)
guard="$audit_dir/ReductionGuard.lean"
child_guard="$audit_dir/ChildGuard.lean"
parent=$(awk '/^import OMAReductions\./ {print $2; exit}' "$guard")
module=$(awk '/^import OMAReductions\./ {print $2; exit}' "$child_guard")
lake build "$parent"
tmp_dir=$(mktemp -d)
trap 'rm -rf "$tmp_dir"' EXIT
mkdir "$tmp_dir/OMAReductions"
for obj in "$PWD"/.lake/build/lib/lean/OMAReductions/*.olean; do
  [[ ${obj##*/} == "${module#OMAReductions.}.olean" ]] && continue
  ln -s "$obj" "$tmp_dir/OMAReductions/"
done
reduction="$tmp_dir/OMAReductions/${module#OMAReductions.}.lean"
sed '/^example : _root_\.OMA\./,$d' "$guard" > "$reduction"
lake env lean "$guard"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -j 1 --root="$1" -o "${2%.lean}.olean" "$2" && lean -j 1 "$3"' _ "$tmp_dir" "$reduction" "$child_guard"
