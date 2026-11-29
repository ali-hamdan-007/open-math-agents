#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fc="${CHAIN_ROOTS_FC:-$root/../fc1052}"
lean="${CHAIN_ROOTS_LEAN:-$root/../lean1052-runtime/bin/lean}"
export LEAN_PATH="$root:$fc/.lake/build/lib/lean"
for package in "$fc"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$package"
done

run_lean() {
  local module="$1"
  "$lean" --root="$root" -o "$root/$module.olean" "$root/$module.lean"
}

python3 "$root/verify_chain_roots.py"
run_lean ChainModuloFive
run_lean ChainRootCertificates

if [[ ${1-} == --excerpt ]]; then
  run_lean ScratchBalanceExcerpt
  exit
fi

# These module files are the published upstream reductions, in dependency order.
for step in R2 R2_H2_R3 R2_H2_R3_H1_R3 R2_H2_R3_H1_R3_H1_R1; do
  run_lean "OMAReductions/R_Erdos1052_erdos_1052_$step"
done

run_lean ChainRootBalance
