# Bounding the cost of a block in Rocq

[Paper](../pdf-reports/2026-12-14-record.pdf) · [LaTeX](report.tex) · [Run notes](../working-notes/2026-12-14-record.md) · [UTC journal](../working-notes/2026-12-14-record.tsv) · [General guide](../docs/) · [Loop budget calculator](budget.html)

**The record remains open.** This is a local four-hour study under `Candidate.Round`. The ROM, software guest, compiler, challenge and `submission/` are unchanged. No package was submitted.

## Main results

For a qualifying execution with a ready source state and minimal clock, [Weighted.pointwise](proof/Weighted.v) proves a matching halt within `5,072,256 × Weighted.best s k + 5,186,101` RISC-V steps. The estimator takes the minimum of three sums of fixed costs and weighted visits on that same execution. It does not need a hypothesis about loop counts to give a per-execution result.

A uniform bound on that estimator is still missing. A bound of `935062886854843829485664474217` source ticks would give a strict numerical improvement over [the Lean reference](https://github.com/Layr-Labs/evm.fast/blob/57f46429795fdf9b714fe5257be49b057829b1c9/submission/Solution.lean). [Dominance.claim](proof/Dominance.v) proves this implication. Its `best_possible` arithmetic concerns one extra tick in the current linear transfer.

| Proof to open | What is checked | What remains |
| --- | --- | --- |
| [Observation](proof/Observation.v) and [Bridge](proof/Bridge.v) | Request hashing consumes at most 22,318,162,261,191,366,671,830 source ticks. Entry and decoding add at most 5,502,930,250. | Bound validation on the same execution. |
| [InsertScan](proof/InsertScan.v) | Finite charges for 656 of 720 validation functions on the syntactic graph. | 64 callers or callees lack independent prices. |
| [Enumeration](proof/Enumeration.v) and [RecordCount](proof/RecordCount.v) | Exactly seven charged loop sites across six functions in this table. At most `2^691` aggregate visits would suffice for a legal finite K. | Bound those visits over qualifying inputs. This table's fixed cost exceeds the Lean reference. |
| [LocalClaim](proof/LocalClaim.v) and [WideClaim](proof/WideClaim.v) | Each theorem reduces a finite claim to seven independent per-invocation bounds. | Prove its seven `enough` hypotheses, possibly by [counting distinct states](proof/Potential.v). |
| [Bands](proof/Bands.v) and [LayerBound](proof/LayerBound.v) | Frame and transaction loops have distinct charges. Two classes cover other helpers. | Prove the block totals or the combined weighted inequality. |
| [Routes](proof/Routes.v) | Connects local projections, a whole-run count bound and gas-dependent alternatives to the same target theorem. | Each route is conditional. Multipliers in `from_gas` are proposed limits. |

The conditions in the table are alternatives. All must respect the defined challenge domain, including covered rejections. An open site denotes a mathematical obligation. Its measured cost can be small.

## Inspect without a Rocq installation

Open the [loop budget calculator](budget.html) in a browser to change the four proposed visit limits, compare the two scenarios in the paper and see the resulting conditional ceiling. It runs offline and uses exact integer arithmetic. The optional browser test is `python3 test_budget.py /path/to/chrome-headless-shell`.

Run these commands from `experiments/record` in the pinned checkout or in the extracted research archive.

```sh
python3 audit.py
python3 export.py --output checks/results
diff -ru results checks/results
python3 replay.py plan --root Dominance
```

The audit compares source manifests, compiler logs, the explicit final kernel inventory, recursive dependency coverage, arithmetic and regenerated tables. It requires the [bounds study](../bounds/) and the [function profile](../steps/results/hot_functions.csv) from the step study. Python 3.11 or newer suffices. For a new proof check use the replay below.

* [Per-function prices](results/functions.tsv) have 813 rows. The marker `NA` means that table has no price for the function. Zero is a valid number of source ticks, including for functions that do arithmetic without calls or loops.
* [Coverage](results/coverage.tsv) distinguishes proved prices from those conditional on the seven local assumptions. Reachability is computed in [export.py](export.py) and is used only for analysis.
* [Weighted sites](results/weights.tsv) use preorder numbers within each function. The `on_open_path` field follows calls from the children of `run_attempt` until a prepaid callee is reached. The wrapper's own prepass is charged separately. The [seven remaining sites](results/remaining.tsv) also have an independent formal enumeration.
* [Policy comparison](results/policies.tsv) gives exact fixed terms, worst per-site charges, hypothetical caps and conditional K values. [Numerical results](results/results.json) give the full constants for the four classes and local cap scenarios. All K values derived from proposed caps depend on those caps being proved.
* [Run metadata](evidence/run.json) contains the ROM digest, pinned revision, UTC clock, public benchmark snapshots and aggregate resource readings. [Compilation output](evidence/compile.json.gz) maps module names to the last successful compiler log. The [core](evidence/core.txt.gz), [inversion](evidence/inverse.txt.gz) and [final](evidence/round.txt.gz) kernel logs record the independent checks.
* The [assumptions transcript](evidence/assumptions.txt) pairs each query in [assumptions.in](assumptions.in) with its Rocq output. The seven-site enumeration is closed under the global context. The other eight results use subsets of the five foundations listed in the [verifier policy](https://github.com/Layr-Labs/evm.fast-rocq/blob/fd1d3acc20516a573332e3872d4667f51494fb53/verifier/policy.py). Explicit premises on loop counts appear in the theorem statements. `Print Assumptions` does not discharge those premises.

## Replay the kernel checks

Use the [Rocq repository](https://github.com/Layr-Labs/evm.fast-rocq/tree/fd1d3acc20516a573332e3872d4667f51494fb53) at `fd1d3acc20516a573332e3872d4667f51494fb53` with submodules initialized. Apply the experiment files under `experiments/`. The local study used Rocq 9.3.0, compatible Stdlib, OCaml 5.5.2, Dune 3.24.2, Linux cgroup v2, GNU time and Python 3. The official verifier has a separate environment.

Run the following in a fresh checkout for a cold rebuild. All descendants share a single limit. The earlier dependencies alone can take hours.

```sh
cd experiments/record
systemd-run --user --scope -p MemoryMax=9500000000 -p MemoryHigh=9100000000 -p MemorySwapMax=0 bash
export OCAMLRUNPARAM=o=22
python3 replay.py all
python3 export.py --logs checks --output checks/results
diff -ru results checks/results
```

`all` checks the pinned manifests, builds the required trusted dependencies serially, compiles the necessary earlier `Candidate` proofs, compiles each selected `Candidate.Round` source, compares its imports and digest with `.glob`, then requests a recursive check. `python3 replay.py all --root Dominance` selects a single result and its dependencies. Use a separate directory for focused rebuilds if other objects are already installed. An isolated edit to an upstream object can invalidate downstream objects.

With the earlier libraries already compiled, the steps below repeat the grouped checks from the recorded run. The two recursive commands cover all dependencies loaded by the final incremental command. Set aside several hours, especially for the compiler back end.

```sh
python3 replay.py compile
python3 replay.py check --root Bridge Compressions Octets
mv checks/check.log checks/core.log
python3 replay.py check --root SparseDispatch SparseWeights
mv checks/check.log checks/inverse.log
python3 replay.py incremental
bash run.sh repl -quiet < assumptions.in > checks/assumptions.txt 2>&1
```

`-norec` loads dependencies without rechecking them and explicitly checks each named library. In the archived run, the two recursive checks covered 906 and 605 libraries, with overlap. The incremental check covered all 321 experiment modules and loaded 871 dependencies. The inventory compares their names as sets. Library-wide summaries can include additional axioms from unrelated imports. [The official verifier](../../docs/SUBMISSIONS.md) determines admissibility of a specific submission. VM conversions used here were replayed with bytecode conversion enabled.

## Rebuild the paper

The checked-in vector figures allow an offline build with Tectonic 0.17.0 and a populated TeX cache. The optional figure generator uses Matplotlib 3.11.2 with NumPy 2.5.5 and reads the earlier winning traces and exclusive function profile.

```sh
python3 figures.py
tectonic --only-cached report.tex
mv report.pdf ../pdf-reports/2026-12-14-record.pdf
```

See the [study notes](../working-notes/2026-12-14-record.md) for proof dependencies, outstanding invariants and run details. The [prior proof guide](../bounds/README.md) describes the source-to-target transfer and earlier provenance.

## Make a portable copy

In the Git checkout with the studies tracked, run `python3 package.py /path/to/new.zip`. The [packaging script](package.py) audits the results and bundles all three studies, the shared documentation, the papers and a small set of pinned reference files needed for offline inspection. Extract into a fresh directory. The archive omits compiled Rocq objects, working directories and the upstream build. Copy only `experiments/` into the pinned repository for a fresh proof replay.
