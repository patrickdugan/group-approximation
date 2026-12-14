#!/usr/bin/env bash
set -euo pipefail
cd "$(realpath "$1")"
export LEAN_PATH="$PWD:$LEAN_PATH"
check() {
  local f="$1"
  echo "CHECK $f"
  lean -DwarningAsError=true -o "$(dirname "$f")/$(basename "$f" .lean).olean" "$f"
}
for f in GA08/LedgerKernel.lean GA08/Semantic.lean GA09/GramKernel.lean GA09/GramSoundness.lean GA10/PathKernel.lean GA10/PathSoundness.lean GA10/Table.lean GA11/Data.lean GA11/Primitive.lean GA11/FlowBridge.lean GA12/Aggregate.lean; do
  check "$f"
done
export -f check
check_shard() {
  local n="$1"
  check "GA08/Shard$n.lean"
  check "GA10/Shard$n.lean"
  check "GA12/Bound$n.lean"
}
export -f check_shard
# Use a sequential pilot to catch integration errors before the full replay.
check_shard 000
echo PASS_GA12_CONCRETE_PILOT
seq -w 1 42 | sed 's/^/0/' | xargs -P 2 -n 1 bash -c 'set -euo pipefail; check_shard "$1"' _
check GA12/Concrete.lean
echo PASS_GA12_CONCRETE_KERNEL
