#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'from search import group; print(group())'
out=$PWD/results/rocq.log
mkdir -p ../../.artifacts/step-data/proof
cp CountBounds.v ../../.artifacts/step-data/proof/
cd ../../.artifacts/step-data/proof/
{
    rocq --version
    rocq compile -q CountBounds.v
    rocq check -silent CountBounds
    sha256sum CountBounds.v CountBounds.vo
    echo "CountBounds passed rocq check"
} | tee "$out"
