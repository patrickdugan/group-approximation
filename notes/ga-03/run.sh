#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
node -e 'const fs=require("fs"),cp=require("child_process"); for(const f of ["notes/ga-03/manifest.json","notes/ga-02/p13-manifest.json"]){for(const b of JSON.parse(fs.readFileSync(f)).source_blobs){const got=cp.execFileSync("git",["hash-object",b.path],{encoding:"utf8"}).trim(); if(got!==b.sha)throw Error("source drift: "+b.path)}}'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
node notes/ga-02/replay-p13.js . > "$work/p13.json"
node notes/ga-03/replay-rotation.js . > "$work/rotation.json"
node notes/ga-03/verify-bounds.js . > "$work/bounds.json"
node -e 'const fs=require("fs"),a=require("assert"); const m=JSON.parse(fs.readFileSync("notes/ga-03/manifest.json")); const old=JSON.parse(fs.readFileSync("notes/ga-02/p13-manifest.json")); const r=n=>JSON.parse(fs.readFileSync(process.argv[1]+"/"+n+".json")); a.deepStrictEqual(r("p13"),old.results); a.deepStrictEqual(r("rotation"),m.rotation); a.deepStrictEqual(r("bounds"),m.bounds); console.log(m.bounds)' "$work"
