#!/usr/bin/env bash
# Run from a clean copy of this directory, in a memory-limited cgroup.
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'from search import group; print(group())'
root="$(cd ../.. && pwd)"
data="$root/.artifacts/step-data"
mkdir -p "$data"
cd "$data"

fetch_checked() {
    local output=$1 url=$2 sha=$3
    if ! test -s "$output"; then
        curl --fail --location --silent --show-error --retry 3 "$url" --output "$output"
    fi
    printf '%s  %s\n' "$sha" "$output" | sha256sum --check
}

if [[ $1 == fixtures ]]; then
    fetch_checked fixtures_zkevm.tar.gz \
        https://github.com/ethereum/execution-specs/releases/download/tests-zkevm%40v21.0.1/fixtures_zkevm.tar.gz \
        42fa627e2e262b109ce29d255fb9c11baa297246f759c6edaf0e58f58d4aa205
    fetch_checked converter.py \
        https://raw.githubusercontent.com/Verified-zkEVM/evm-asm/7e65e4d024718f704226cd795f3d03d4e9aafe13/scripts/eest-stateless-to-input.py \
        537aef7b861a6c8d57467975581a706b5bfcb5b247b3a93e97253fbabd947c19
    tar -xzf fixtures_zkevm.tar.gz
    python3 converter.py --fixtures-dir fixtures --out-dir inputs --limit 0 --verify-input-parity
elif [[ $1 == source ]]; then
    rev=847c84a8fb8801c4239af160699d955e37102da5
    if ! test -d source-model; then
        git clone --no-checkout https://github.com/flamingoponderado/rocq-init-e.git source-model
        git -C source-model checkout --detach "$rev"
    fi
    cd source-model
    test "$(git rev-parse HEAD)" = "$rev"
    for file in reference-lock.json source/init-e-baseline/MANIFEST.json \
            theories/Guest/{Ast,HostMemory,GasLimit}.v theories/InitE/{Observations,SourceSemantics}.v \
            source/stateless-pancaketh/Guest/guest-software.pp.pnk; do
        cmp "$root/$file" "$file"
    done
    test "$(git -C "$root/vendor/galette" rev-parse HEAD)" = 52220d8e7efa464a0fa04c8511593c907652905f
    if ! test -e vendor/galette/theories; then
        ln -s "$root/vendor/galette/theories" vendor/galette/theories
    fi
    dune build --root . -j 2 tools/eest-runner/src/eest_runner.exe
elif [[ $1 == analysis ]]; then
    python3 -m pip install --only-binary=:all: --target "$data/pythonlibs" \
        unicorn==2.1.4 matplotlib==3.11.2 numpy==2.5.5
    fetch_checked tectonic.tar.gz \
        https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%400.17.0/tectonic-0.17.0-x86_64-unknown-linux-musl.tar.gz \
        8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7
    tar -xzf tectonic.tar.gz tectonic
else
    echo "Expected fixtures, source or analysis" >&2
    exit 2
fi
