#!/usr/bin/env bash
set -euo pipefail
cd "$(realpath "$1")"
export LEAN_PATH="$PWD:$LEAN_PATH"
check() {
    local f="$1"
    echo "CHECK $f"
    lean -DwarningAsError=true -o "$(dirname "$f")/$(basename "$f" .lean).olean" "$f"
}
check GA08/LedgerKernel.lean
# Bound resource contention; independent shards can be checked in parallel.
export -f check
printf '%s\n' GA08/Shard*.lean GA08/Factors.lean | xargs -P 2 -n 1 bash -c 'set -euo pipefail; check "$1"' _
check GA08/Total.lean
echo PASS_GA08_LEDGER_KERNEL
