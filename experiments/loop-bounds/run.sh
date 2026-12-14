#!/usr/bin/env bash
# Run in a memory-limited cgroup, as in the original bounds experiment.
set -euo pipefail
cd "$(dirname "$0")/../.."
slice=/sys/fs/cgroup$(cut -d : -f3 /proc/self/cgroup)
while [[ "$slice" != /sys/fs/cgroup ]]; do
  if [[ -f "$slice/memory.max" && $(cat "$slice/memory.max") != max &&
        $(cat "$slice/memory.max") -le 9500000000 && $(cat "$slice/memory.swap.max") == 0 ]]; then
    break
  fi
  slice=$(dirname "$slice")
  [[ "$slice" != / ]] || exit 1
done
[[ "$slice" != /sys/fs/cgroup ]] || { echo 'A memory limit of at most 9.5 GB and no swap are required.' >&2; exit 1; }
d=experiments/loop-bounds
flags=(-Q _build/default/galette-theories Galette -Q _build/default/theories InitE
       -Q experiments/bounds/proof Candidate -Q experiments/record/proof Candidate.Round
       -Q "$d/proof" Candidate.VisitBounds)
export OCAMLRUNPARAM=o=22
mode=$1
shift
case "$mode" in
  compile)
    for name in "$@"; do
      echo "$(date -u +%FT%TZ) $name"
      rocq compile -q -time "${flags[@]}" "$d/proof/$name.v"
    done ;;
  check) rocq check -bytecode-compiler yes -o "${flags[@]}" "$@" ;;
  repl) rocq repl -q "${flags[@]}" "$@" ;;
  *) echo 'Use compile, check or repl' >&2; exit 2 ;;
esac
