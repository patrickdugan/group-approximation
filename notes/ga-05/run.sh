#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
# Revalidate the inherited source binding and exact parent certificates.
GA04_REPLAY_PARENTS=1 bash notes/ga-04/run.sh
out="$(realpath -m "$1")"
mkdir -p "$out"
python3 notes/ga-05/certificate.py discover --root . --factor "$out/affine-factor.json" --receipt "$out/discovery-receipt.json"
# Fresh process, no access to the floating-point Gram candidate.
python3 notes/ga-05/certificate.py verify --root . --factor "$out/affine-factor.json" --receipt "$out/ci-receipt.json"
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
p=Path(sys.argv[1])
a=json.loads((p/'discovery-receipt.json').read_text())
b=json.loads((p/'ci-receipt.json').read_text())
a['discovery']=None
assert a==b
print('Exact re-verification of the generated rational factor passed:', b['factor_sha256'])
PY
