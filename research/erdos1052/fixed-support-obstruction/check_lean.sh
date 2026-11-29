#!/usr/bin/env bash
set -euo pipefail
work_dir=$(cd "$(dirname "$0")" && pwd -P)
cd "$work_dir/../fc1052"
module_path="$PWD/.lake/build/lib/lean"
for package_path in .lake/packages/*/.lake/build/lib/lean; do
  module_path="$module_path:$PWD/$package_path"
done
{
  cat "$work_dir/SmallRepeatedPrime.lean"
  cat <<'LEAN'
#print axioms FixedRepeatedCard.small_member_of_failure
#print axioms FixedRepeatedCard.bound_of_fixed_member
LEAN
} | LEAN_PATH="$module_path" ../lean1052-runtime/bin/lean -j2 --stdin
