#!/bin/bash
# Serial replay in the prescribed cgroup. Start in experiments/bounds.
set -euo pipefail
cd "$(dirname "$0")"
export OCAMLRUNPARAM=o=22
sha256sum --check --quiet sources.sha256
echo '2ce35ede086b882d8ab68c4b1a1486919a5f4e475cffeaf43b0a85c59f78ce6d  ../../submission/rom.bin' | sha256sum --check
python3 rebuild.py deps --aux
python3 rebuild.py compile --aux
python3 evidence/check_build.py
for roots in 'ExactMaximum Main' 'TightJoint FinalBudget StrideTotals Msm InputCap' 'TracePeak' 'BoundsROM BoundFormula' 'Inventory Examples Executed'; do
  read -ra modules <<< "$roots"
  python3 rebuild.py audit --root "${modules[@]}"
  mv checks/audit.txt "checks/full-${modules[0]}.txt"
done
python3 rebuild.py extra
