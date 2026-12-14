# Finite RISC-V execution bounds for evm.fast in Rocq

Read the [ten-page paper](../pdf-reports/2026-12-14-bounds.pdf) or open the [LaTeX source](report.tex).
The [journal](../working-notes/2026-12-14-bounds.tsv) records UTC time, elapsed seconds and progress during 28,800 seconds of proof development on 14 December 2026.

[Working notes](../working-notes/2026-12-14-bounds.md)

**The numerical record remains open.** No submission was sent. The baseline ROM, statement, guest, Galette and `submission/` are unchanged. The results are local Rocq theorems under the module prefix `Candidate`.

## Start here

| File | Result |
| --- | --- |
| [ExactMaximum.v](proof/ExactMaximum.v) | Least finite certificate, separate accepted and rejected maxima, attained if the class is nonempty |
| [Explicit.v](proof/Explicit.v) and [TightSpace.v](proof/TightSpace.v) | Unconditional closed form `2^251256143873`. Far above the harness ceiling |
| [SlimResult.v](proof/SlimResult.v) | Actual transfer `EntryBudget b -> Certificate` at `5072256*b+5186101` |
| [SlimScore.v](proof/SlimScore.v) | Symbolic certificate, exact threshold for this transfer, and a sufficient joint phase budget |
| [SmartBudget.v](proof/SmartBudget.v) | Top-level overhead of 5,502,930,250 source ticks outside two calls |
| [Profile.v](proof/Profile.v), [TracePeak.v](proof/TracePeak.v) and [ProfileScore.v](proof/ProfileScore.v) | Clock conservation over nine phases and composition of per-phase limits |
| [Quantity.v](proof/Quantity.v) and [NumericWitness.v](proof/NumericWitness.v) | Necessary loop counts for any run costing at least the Lean reference |
| [EveryBlock.v](proof/EveryBlock.v) and [Grid.v](proof/Grid.v) | Exact reduction to finite inputs, then to visible payload and length word for source budgets |
| [Exhaustive.v](proof/Exhaustive.v) and [WitnessMax.v](proof/WitnessMax.v) | Dyadic search for the first native halt and a separate upper bound with no source-termination test |
| [CompleteInputs.v](proof/CompleteInputs.v) | Equivalence of beating the record and one timeout test over the reduced class |
| [CompactReport.v](proof/CompactReport.v) | Timeout at 23,065 for every input and lower and upper bounds on each qualifying run |
| [RecordProof.v](proof/RecordProof.v) and [InputProjection.v](proof/InputProjection.v) | Arithmetic comparisons, conditional empirical calibration and tests for a target near the measurements |
| [Msm.v](proof/Msm.v) and [InputCap.v](proof/InputCap.v) | G2 pair loop and the guest division routine |
| [Inventory.v](proof/Inventory.v), [Executed.v](proof/Executed.v) and [Examples.v](proof/Examples.v) | Auxiliary path bounds under explicit control-flow premises |

The main open obligation is a uniform numerical ceiling on the sum of the actual request hash-tree and verification clock drops on one qualifying run. The threshold is `935062886854843829480161543967`. See `SlimScore.joint_sufficient`. Alternatively, `SlimResult.complete` needs a whole-run source clock ceiling at most `935062886854843829485664474217` for a strict numerical improvement. The Lean source ceiling has not been proved in Rocq.

The input domain is the issued gas filter, source termination, and covered outcomes. No extra size check is added. `priced` changes the claim field and preserves all other submission fields. Rocq's capitalized `Admitted s` in the challenge is an artifact predicate. No local theorem uses the proof-closing command of that name. VM conversions in the proofs are checked at closing and replayed with bytecode enabled.

## Inspect the evidence without the toolchain

From the extracted `experiments/bounds` directory, with Python 3.11 or newer, run

```sh
sha256sum --check --quiet sources.sha256
python3 audit.py
python3 export_results.py
```

The audit checks the authoritative source hashes and the union of the recorded kernel checks. It is an inventory check. For a fresh proof check use the next section. Compressed logs under `evidence/` contain the commands, exit codes, resource use and Rocq context summaries. The full import summary includes `Stdlib.Sets.Ensembles.Extensionality_Ensembles` in addition to the five logical foundations. It is a library-wide summary. Compliance of an individual submitted theorem requires the official verifier.

## Rebuild on Linux

This tree belongs in the pinned [Rocq repository](https://github.com/Layr-Labs/evm.fast-rocq/tree/fd1d3acc20516a573332e3872d4667f51494fb53). The zip contains paths starting at `experiments/`. For a separate checkout use

```sh
git clone https://github.com/Layr-Labs/evm.fast-rocq.git
cd evm.fast-rocq
git checkout --detach fd1d3acc20516a573332e3872d4667f51494fb53
git submodule update --init --recursive
python3 -m zipfile -e /path/to/evm-fast-bounds.zip .
cd experiments/bounds
```

The existing workspace already contains this checkout. Galette is at `52220d8e7efa464a0fa04c8511593c907652905f`. Local tools were Rocq 9.3.0, OCaml 5.5.2, Dune 3.24.2, Python 3, GNU time and Linux cgroup v2. Use a shell with the matching Rocq runtime and Stdlib on PATH. The official harness instead uses its own pinned OCaml 5.2.1 switch. A cold build takes hours.

Run all research commands in a single scope. The shell below limits itself and all descendants to an aggregate 9.5 decimal GB with swap disabled.

```sh
systemd-run --user --scope -p MemoryMax=9500000000 -p MemoryHigh=9100000000 -p MemorySwapMax=0 bash
bash replay.sh
```

The script verifies the ROM and sources, builds the selected dependencies serially, compiles all modules in dependency order, checks imports against the .glob files and runs grouped kernel checks. Logs are written to `checks/`. The final incremental group requests each additional library explicitly with `-norec`. Prior groups check their dependencies recursively. The archived run split those additional checks into smaller groups. An independent recursive replay of every root at once is available via `python3 rebuild.py audit --aux` after compilation. A combined process can need more memory than the grouped checks. The guard in `run.sh` rejects uncapped runs.

For a focused rebuild, for example of the source clock observer, use the same capped shell

```sh
export OCAMLRUNPARAM=o=22
python3 rebuild.py plan --root TracePeak
python3 rebuild.py deps --root TracePeak
python3 rebuild.py compile --root TracePeak
python3 rebuild.py check --root TracePeak
```

Avoid rebuilding selected dependencies in a directory of old downstream objects unless those consumers are recompiled too. The graph reader is tailored to the qualified import style of these files. The .glob audit compares it with Rocq's imports. The native-path pricing function is in `NativeReserve.v`, separate from `Reserve.v`, which moves the source main declaration. An earlier experimental build gave both modules the same name at different times. The final tree separates them and rebuilds the affected native-path proofs.

## Tables and paper

* `decoder.tsv` reports six stages of decoder pricing. The individual tables list all 813 functions. An open cell carries no finite price from that analysis.
* `fees.tsv` reports per-owner loop charges, `strides.tsv` the loop classification and `tariff.tsv` the stack entry and repeat charges. `export_results.py` reproduces the decoder and tariff tables from the archived VM output. Pass `checks` as its argument to use the logs of a fresh compilation.
* `cycles.tsv`, `windows.tsv` and `prices.tsv` list derived native costs and offsets in bytes relative to the beginning of native code. These are exploratory data. The authoritative path assumptions appear in the theorems. In particular, proving the accounting relation for every challenge execution remains open.
* `evidence/source_checks.jsonl`, `phase_examples.csv` and `hot_functions.csv` are copies of data from the earlier two-hour search under `experiments/steps/results/`. That study distinguishes direct measurements and guarded trace reuse. The largest observed blocks have no Rocq witness in this proof bundle.
* `figures.py` uses Matplotlib 3.11.2 and NumPy 2.5.5. To rebuild with the supplied vector figures only, run `tectonic report.tex` with Tectonic 0.17.0. Move the result with `mv report.pdf ../pdf-reports/2026-12-14-bounds.pdf`. The optional plot regeneration command is `python3 figures.py`.

## Provenance

The selected .v files are the proof sources. Several were initially derived by mechanical transformations of upstream proof fragments and subsequently edited. Comments mentioning development generators refer to that process. No generator is required for compilation. Local adaptations include quantitative versions of Galette simulations and the reduced RISC-V encoder proofs. Upstream license texts are in [licenses](licenses/).

The public [Lean benchmark](https://api.yukon.org/api/benchmarks/6233fccb-45f5-4d4f-a089-fa870a631b7e) and [Rocq benchmark](https://api.yukon.org/api/benchmarks/6d5b70a5-625e-4d9b-84ed-a6e0760ba928) were queried again after the proof window. [The Lean reference](https://github.com/Layr-Labs/evm.fast/blob/57f46429795fdf9b714fe5257be49b057829b1c9/submission/Solution.lean) is pinned to commit `57f46429795fdf9b714fe5257be49b057829b1c9`. Its exact public score was `47428783382268027431716385433421388960927`. Removing four timing digits yields the reference K used in the proofs. Rocq's public claim was infinity.

## Replay log details

The proof window used Rocq MCP Evolve for interactive work inside the capped slice, and the command-line compiler and kernel checker for the archived builds. The kernel checks are independent of MCP. In particular, see `evidence/mcp.txt` for one interactive goal.

The final build contains 389 core modules and 151 native-study modules, with two identical dependencies counted once, for 538 distinct modules. The six `piece*.txt.gz` files check all 151 native modules explicitly after resolving the name overlap. The pre-rename log is retained only as history. An intermediate superseded batch job in the journal exited with status 143. The replay inventory does not count it.

Rocq prints “Admitting library” when an incremental check loads a previously checked dependency. The inventory requires every such import to be covered by the fully recursive baseline replay or the set of checked local modules. Run the grouped build in a clean checkout to verify the proofs independently. The spelling of theorem names and imports in the shipped sources takes precedence over intermediate notes in the journal.
