#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
out="$(realpath -m "$1")"
mkdir -p "$out"
# Every new exact result uses the existing, already published GA-05 factor.
GA04_REPLAY_PARENTS=1 bash notes/ga-04/run.sh
python3 notes/ga-05/certificate.py verify --root . --factor notes/ga-05/affine-factor.json --receipt "$out/ga05-reverified.json"
python3 - "$out" <<'PY'
import json,sys
from pathlib import Path
a=json.loads(Path('notes/ga-05/ci-receipt.json').read_text())
b=json.loads((Path(sys.argv[1])/'ga05-reverified.json').read_text())
assert a==b
assert a['factor_sha256']=='b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c'
PY
python3 notes/ga-06/test_algorithms.py | tee "$out/algorithm-controls.json"
python3 notes/ga-06/transport.py notes/ga-05/affine-factor.json --root . --receipt "$out/transport-receipt.json"
python3 notes/ga-06/bounds.py "$out/transport-receipt.json" --receipt "$out/bounds-receipt.json"
python3 - "$out" <<'PY'
import json,sys
from pathlib import Path
p=Path(sys.argv[1]); a=json.loads((p/'transport-receipt.json').read_text()); b=json.loads((p/'bounds-receipt.json').read_text())
assert a['source_binding']['GA06_exact_signed_cost_bindings']==72
assert a['factor_sha256']==b['transport_factor_sha256']=='b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c'
assert b['status']=='PASS_GA06_BOUNDS' and all(b['tests'].values())
PY
