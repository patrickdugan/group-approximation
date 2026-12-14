#!/usr/bin/env bash
# Isolate the intended theorem's dependency closure. No global source-scan bypass.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
out="${GA02_OUT:-$PWD/ga02-logs}"
mkdir -p "$out"
git rev-parse HEAD | tee "$out/revision.txt"
# Validate the exact upstream blobs before computing the independent certificate.
node -e 'const fs=require("fs"),cp=require("child_process"); const m=JSON.parse(fs.readFileSync("notes/ga-02/p13-manifest.json")); for(const b of m.source_blobs){const got=cp.execFileSync("git",["hash-object",b.path],{encoding:"utf8"}).trim(); if(got!==b.sha)throw Error("source blob changed: "+b.path)}'
node notes/ga-02/replay-p13.js . | tee "$out/p13.json"
node -e 'const fs=require("fs"); const got=JSON.parse(fs.readFileSync(process.argv[1])); const want=JSON.parse(fs.readFileSync("notes/ga-02/p13-manifest.json")).results; require("assert").deepStrictEqual(got,want)' "$out/p13.json"
lake exe cache get 2>&1 | tee "$out/cache.log"
lake build PalomarChallenge PalomarSolution GroupApproximation.Meta.AxiomGuard 2>&1 | tee "$out/build.log"
lake env lean notes/ga-02/EndpointAudit.lean 2>&1 | tee "$out/axioms.log"
for side in Challenge Solution; do
  lake env lean "scripts/Palomar${side}Type.lean" > "$out/$side.raw" 2>&1
  sed -n '/^declaration:/,$p' "$out/$side.raw" > "$out/$side.txt"
  test -s "$out/$side.txt"
done
diff -u "$out/Challenge.txt" "$out/Solution.txt" | tee "$out/statement.diff"
lake env leanchecker --fresh Palomar.Solution 2>&1 | tee "$out/leanchecker.log"
