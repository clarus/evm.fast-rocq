# From loop visits to a block bound

[Paper](../pdf-reports/2026-12-14-loop-bounds.pdf) · [LaTeX](report.tex) · [Interactive calculator](calculator.html) · [General guide](../docs/live-loops.md) · [Working notes](../working-notes/2026-12-14-loop-bounds.md) · [UTC journal](../working-notes/2026-12-14-loop-bounds.tsv)

**No unconditional finite certificate yet.** The current target of `3053397678026339244104055594272580277` RISC-V steps is 35.62% below the Lean reference. The theorem is conditional. The challenge, guest, Galette, ROM and official submission are unchanged. This study builds on [the previous attempt](../record/) and [the source-to-target proof library](../bounds/) under the local namespace `Candidate.VisitBounds`.

## Shortest route to the target

[EntryTarget.first_only](proof/EntryTarget.v) needs exactly two facts.

1. `EntryTarget.start` bounds the `run_frames` loop from each reachable first entry by `2^28` turns. A bound on the number of frames concurrently alive does not suffice.
2. `CertificateChain.residual` is a `StageBudget` of `615411835253694062620417023` on `SmallResult.residual`. It covers the actual weighted visits across a whole qualifying execution, including early exits and exceptions. The [165 positive tariffs](results/residual.tsv) on the open call graph belong to 96 functions.

[Original.four](proof/Original.v) recovers the earlier four budgets from these two. [MixedLedger.pay](proof/MixedLedger.v) permits trade-offs among actual costs on a single block. [ResidualLimit.sharp](proof/ResidualLimit.v) proves that with the established independent F, T and H allowances the largest residual that strictly improves on the [Lean reference](https://api.yukon.org/api/benchmarks/6233fccb-45f5-4d4f-a089-fa870a631b7e) is `1124712580676324351781889488`. This is a threshold for one pricing formula. [Rocq](https://api.yukon.org/api/benchmarks/6d5b70a5-625e-4d9b-84ed-a6e0760ba928) was still at the infinity score during this run.

## Proof map

| Starting point | Checked result | Remaining premise |
| --- | --- | --- |
| [HeapBound](proof/HeapBound.v) and [HeavyClaim](proof/HeavyClaim.v) | At most 11,440 transaction-loop turns including an exiting iteration | None beyond the definitions of reachability and covered execution |
| [Euclidean](proof/Euclidean.v) | `fq12_inv` outer, inner and auxiliary limits of 13, `12 × 2^256` and 13 | None beyond reachability |
| [Unconditional](proof/Unconditional.v) and [Coverage](proof/Coverage.v) | 745 of 813 functions priced locally, including 671 of 720 on the validation graph | Validation as a whole remains unpriced |
| [HeavyRates](proof/HeavyRates.v) | 11 per-invocation caps. The aggregate large-loop count is at most `7545877695360164857153100` given the transaction and frame caps | Local frame-loop cap |
| [SmallResult](proof/SmallResult.v) | A fixed reserve of `3558184388996074829145089` plus the residual covers the small-loop tally | Frame cap and a uniform residual bound for a numerical conclusion |
| [CertificateChain.lean](proof/CertificateChain.v) | Sufficient local rules for the tighter certificate | Frame and start rules for one invariant, prepared-root gas plus spill at most `268435453`, residual bound |
| [CertificateChain.wide](proof/CertificateChain.v) | Sufficient local rules for a finite `9.5192 × 10^171` target | Frame and start rules at `2^65 + 1` and the four memory conditions below |

The wide route uses [TableGuard.separate](proof/TableGuard.v), [PruneSites.disjoint](proof/PruneSites.v), [FillCode.disjoint](proof/FillCode.v) and [PoolRelease.restored](proof/PoolRelease.v). Their checked consequences are in [TrimTurns](proof/TrimTurns.v), [PruneBound](proof/PruneBound.v), [FillBound](proof/FillBound.v) and [PoolAll](proof/PoolAll.v). [Frontier](proof/Frontier.v) tests these four families and the frame cap separately.

For the frame invariant, read [RootInputs](proof/RootInputs.v), [FrameChain](proof/FrameChain.v) and [FrameContract](proof/FrameContract.v) first. [AccountMap](proof/AccountMap.v) gives the final dispatcher rules. Among 87 distinct handlers, 72 are derived under shared conditions and one more uses bounded `PUSH` arguments. See the [complete list](results/handlers.tsv). [NativeDispatch](proof/NativeDispatch.v) leaves [17 native effects](results/precompiles.tsv). [FinishAction](proof/FinishAction.v) still needs creation and resumption rules. These are assumptions on an attempted invariant, not known facts about all executions.

## Explore the step ceiling

Open [the calculator](calculator.html) locally. The two sliders vary H and R at fixed F and T. Use the maximum and one-unit buttons to compare adjacent integers around the Lean threshold. The interface uses exact integer arithmetic for all costs and rounds only the chart coordinates. Each point describes a possible budget, without asserting that such an execution exists. Run `python3 test_calculator.py /path/to/chrome-headless-shell` for the optional browser checks at desktop and mobile widths.

## Reproduce the evidence

Run from this directory. The offline checks use the Python standard library. The archive includes earlier studies and the pinned inputs these checks read.

```sh
python3 audit.py
python3 export.py --output checks/results
diff -ru results checks/results
```

The [run record](evidence/run.json) contains the proof clock, the excluded intervals, cgroup readings, benchmark snapshots and digests. The [compiler records](evidence/compile.json.gz) hold the last successful log for each module. Four kernel logs cover [core](evidence/core.txt.gz), [inversion](evidence/inverse.txt.gz), [parent proofs](evidence/parents.txt.gz) and [new proofs](evidence/study.txt.gz). After normalizing trailing blank lines we rebuilt 237 modules. The [object comparison](evidence/objects.tsv) records that 47 serialized VM sections changed. The library, summary and opaque proof sections matched. The [final replay](evidence/final.txt.gz) checks all 398 modules again. [Print Assumptions](evidence/assumptions.txt) records theorem-specific dependencies. Three of the 24 queries were closed under the global context. The rest use subsets of classical choice of a witness, excluded middle, dependent functional extensionality, propositional extensionality and proof irrelevance. The audit checks sets of library names across groups, source manifests, compiler success, assumption output and every exported table. It does not rerun the kernel.

## Rebuild and recheck in Rocq

Use a fresh checkout of [the pinned repository](https://github.com/Layr-Labs/evm.fast-rocq/tree/fd1d3acc20516a573332e3872d4667f51494fb53) including submodules. Overlay the `experiments/` tree. Install the pinned build dependencies. The recorded environment used Rocq 9.3.0 with Stdlib, OCaml 5.5.2, Dune 3.24.2, Python 3, GNU time and Linux cgroup v2. The earlier compiler proofs can take hours. Start all of the following in one scope.

```sh
cd experiments/loop-bounds
systemd-run --user --scope -p MemoryMax=9500000000 -p MemoryHigh=9100000000 -p MemorySwapMax=0 bash
export OCAMLRUNPARAM=o=22
python3 replay.py all
python3 export.py --logs checks --output checks/results
diff -ru results checks/results
bash run.sh repl < assumptions.in > checks/assumptions.log 2>&1
```

`all` checks the three manifests and the ROM, builds trusted dependencies, compiles all necessary local modules serially, checks object digests and import lists, then requests a recursive kernel check. To focus on one result use `python3 replay.py all --root EntryTarget` in a clean tree. Use `python3 replay.py plan --root Euclidean` to inspect the order without compiling. The earlier studies use separate namespaces. Keep the three proof directories at their original relative paths.

To reproduce the grouped checks after compiling all three libraries, run the following in the same scope. The grouped replay used all 321 record modules. A build targeting only this study needs 278 of those modules. For a cold grouped replay first build the full parent library using the [record guide](../record/README.md).

```sh
bash run.sh check Candidate.Round.Bridge Candidate.Round.Compressions Candidate.Round.Octets
bash run.sh check Candidate.Round.SparseDispatch Candidate.Round.SparseWeights
(cd ../record && python3 replay.py incremental)
python3 replay.py incremental
```

The last two passes use `-norec` for each explicitly named module. They load earlier dependencies without rechecking them. Our audit verifies that every such dependency was explicitly checked in an earlier pass. The run covered 1,590 distinct libraries. VM conversions were replayed with bytecode conversion enabled. The official verifier separately determines submission eligibility.

## Rebuild the paper and archive

The PDF plots are already supplied. To regenerate them use Matplotlib with a noninteractive backend. The paper was typeset with Tectonic 0.17.0 using a populated cache. The packaging script reads tracked files and pinned reference sources from the local Git checkout. Choose a new output file.

```sh
python3 figures.py
tectonic --only-cached report.tex
cp report.pdf ../pdf-reports/2026-12-14-loop-bounds.pdf
python3 package.py ../../../evm-fast-loop-bounds.zip
```

All computed integers are available without rounding in the [summary](results/summary.json), [cost decomposition](results/layers.tsv), [function prices](results/fees.tsv) and [dependency experiment](results/frontier.tsv).
