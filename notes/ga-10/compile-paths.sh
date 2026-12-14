#!/usr/bin/env bash
set -euo pipefail
cd "$(realpath "$1")"
mode="$2"
export LEAN_PATH="$PWD:$LEAN_PATH"
check() {
  local f="$1"
  echo "CHECK $f"
  lean -DwarningAsError=true -o "$(dirname "$f")/$(basename "$f" .lean).olean" "$f"
}
check GA08/LedgerKernel.lean
check GA09/GramKernel.lean
check GA10/PathKernel.lean
check GA10/Table.lean
export -f check
if [ "$mode" = pilot ]; then
  check GA08/Shard000.lean
  check GA10/Shard000.lean
  echo PASS_GA10_PILOT
else
  printf '%s\n' GA08/Shard*.lean | xargs -P 2 -n 1 bash -c 'set -euo pipefail; check "$1"' _
  printf '%s\n' GA10/Shard*.lean | xargs -P 2 -n 1 bash -c 'set -euo pipefail; check "$1"' _
  check GA10/Total.lean
  echo PASS_GA10_FULL_KERNEL
fi
