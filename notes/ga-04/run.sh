#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
node -e 'const fs=require("fs"),cp=require("child_process"); const m=JSON.parse(fs.readFileSync("notes/ga-04/manifest.json")); for(const b of m.source_blobs){const got=cp.execFileSync("git",["hash-object",b.path],{encoding:"utf8"}).trim(); if(got!==b.sha)throw Error("source drift: "+b.path)}'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
# Optional complete inherited arithmetic and group-word replay:
if [ "${GA04_REPLAY_PARENTS:-0}" = "1" ]; then bash notes/ga-03/run.sh; fi
node notes/ga-04/verify.js . > "$work/ga04.json"
node -e 'const fs=require("fs"),a=require("assert"); a.deepStrictEqual(JSON.parse(fs.readFileSync(process.argv[1])),JSON.parse(fs.readFileSync("notes/ga-04/manifest.json")).results); console.log("GA-04 exact replay matches manifest")' "$work/ga04.json"
python3 notes/ga-04/check_exact.py
