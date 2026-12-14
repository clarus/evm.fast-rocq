#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
slice=/sys/fs/cgroup/$(cut -d : -f3 /proc/self/cgroup)
while [[ ! -e "$slice/memory.max" || $(cat "$slice/memory.max") == max ]]; do
  [[ $slice != /sys/fs/cgroup && $slice != / ]] || exit 1
  slice=$(dirname "$slice")
done
[[ $(cat "$slice/memory.max") -le 9500000000 && $(cat "$slice/memory.swap.max") == 0 ]] || exit 1
dir=experiments/bounds
flags=(-Q _build/default/galette-theories Galette -Q _build/default/theories InitE -Q "$dir/proof" Candidate)
case "$1" in
trusted) shift; dune build -j 1 "$@" ;;
deps) dune build -j 1 theories/InitE/VerificationCore.vo theories/Baseline/BootstrapFfiTrace.vo ;;
compile) shift; for name in "$@"; do
  echo "$(date -u +%FT%TZ) $name"
  rocq compile -time -q "${flags[@]}" "$dir/proof/$name.v"
done ;;
audit) shift; rocq check -bytecode-compiler yes -o "${flags[@]}" "$@" ;;
check) shift; rocq check -bytecode-compiler yes -silent -o "${flags[@]}" "$@" ;;
*) echo 'Use trusted, deps, compile, audit or check' >&2; exit 2 ;;
esac
