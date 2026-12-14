# Counting target steps for the evm.fast Rocq software guest

Read [the paper](../pdf-reports/2026-12-14-steps.pdf) or open its [LaTeX source](report.tex).
The two ranked artifacts are [accepted](winners/overall_accepted.json)
and [rejected](winners/overall_rejected.json). These are empirical measurements
on constructed, offline stateless inputs. Neither the artifacts nor the conditional
arithmetic in [CountBounds.v](CountBounds.v) certify a finite K.

[Working notes](../working-notes/2026-12-14-steps.md)

## Replay one result

This directory goes under `experiments/steps` in the
[pinned repository](https://github.com/Layr-Labs/evm.fast-rocq/tree/fd1d3acc20516a573332e3872d4667f51494fb53).
The checkout already in this workspace has the right layout. The ROM and
Galette remain byte-for-byte upstream. With a standalone copy of this study,
extract the zip at the repository root after cloning the commit.

```sh
git clone https://github.com/Layr-Labs/evm.fast-rocq.git
cd evm.fast-rocq
git checkout --detach fd1d3acc20516a573332e3872d4667f51494fb53
git submodule update --init --jobs 3 --depth 1
python3 scripts/import_baseline.py --check
python3 scripts/import_baseline_metadata.py --check
cd experiments/steps
```

Use Linux x86-64, a C++20 compiler, GCC-compatible assembler, GNU Make
with grouped targets, Python 3.10+ and an address space large enough for
a sparse guest mapping. The complete search also needs OpenSSL with
`KECCAK-256` through `libcrypto.so.3`. For a memory and swap limit shared
by all work, start a parent slice in a systemd user session with cgroup v2.
Use a dedicated slice name. The anchor keeps its high water mark available
between commands. The following limits are in decimal bytes.

```sh
systemd-run --user --unit=evmfast-anchor --slice=evmfast.slice --collect \
  --property=RuntimeMaxSec=5h /usr/bin/sleep infinity
systemctl --user set-property --runtime evmfast.slice MemoryMax=9500000000 MemoryHigh=8300000000 MemorySwapMax=0
systemd-run --user --scope --slice=evmfast.slice bash
```

Run the remaining commands inside that shell from `experiments/steps`.
Winner replay only needs the repository and the included measurements.
Start with a published fixture or the small CPU checks. Full replays can
take hours. The elapsed time varies with the host and never enters the count.

```sh
make run reuse pair
python3 replay.py fixture_rejected
python3 replay.py overall_accepted
python3 replay.py overall_rejected
```

An `.input` file holds an eight-byte little-endian length and the input blob
padded to a multiple of eight bytes. Long inputs and full outputs are gzip
compressed. The SHA-256 in the result describes the unframed blob.
`replay.py` handles both transports. It verifies the recorded output bytes,
phase totals, available opcode and function counts, and the blob hash.
`--direct` disables trace reuse. `--regenerate` rebuilds the input from
its recorded recipe and requires the converted fixtures. The overall
results, the direct search leaders and the published-fixture leaders have
separate names in [winners](winners/).

A small input may also be run with
`printf '%s\n' winners/fixture_rejected.input | ./run --profile`.
Each input path on stdin produces one JSON record. `--slow` selects scalar
decoding, `--output FILE` dumps 65,536 bytes, and `--limit N` sets a
target clock budget. The instrumented ROM is specific to the pinned hashes.
The code generator is a local measurement tool for this release only.

## Data and trust boundaries

* [The main log](results/progress.jsonl) records the monotonic start and stop,
  UTC, active jobs and exclusions. `cases.jsonl` contains the main six-worker
  trials. The archive may store this file as `cases.jsonl.gz`. The readers
  accept either. `accepted.json` and `rejected.json` in the results directory
  are direct-search checkpoints.
* [Follow-ups](results/extended.jsonl) use the same monotonic time origin
  and deadline. They include complete profiles, input parameters, cache
  hits, and SHA-256 digests of the full output. `results/summary.json` and
  [records.csv](results/records.csv) combine the two streams. Only completed,
  in-window outcomes are ranked. Attempts and distinct input digests are
  counted separately. A measured halt is a proxy for the corresponding
  covered source outcome. The 17 full source checks are listed individually.
* [Resource samples](results/memory.jsonl) come from the parent slice.
  Its cumulative `memory.peak` includes page cache and earlier setup work.
  Inner service statistics in the search log describe only those children.
  The virtual 29 GiB guest RAM is reserved lazily. Physical pages are charged
  to the cgroup as touched.
* [The function layout](layout.py) comes from `secPosLen`, the guest source
  and the compiler's declaration order. It checks direct edges against the
  source. [blocks.py](blocks.py) emits bounded host code for fixed RV64 basic
  blocks. [runner.cpp](runner.cpp) also has a scalar decoder, host-memory
  handling, terminal clock accounting and a shadow stack. Sections with an
  elided four-instruction prologue are recognized. Profile ownership is an
  interpretation of the calls. The total is independent of phase choices.
* In profiles, a function triple gives calls, own steps, inclusive steps.
  Opcode triples give calls, steps in `op_dispatch` itself, inclusive steps.
  A caller's inclusive count already includes its children. The phase
  buckets, own steps by function, and ISA histogram each reconcile separately.
  ISA labels `bootstrap`, `terminal` and `mmio` keep those actions separate.
* [reuse.hpp](reuse.hpp) caches a trace starting at `g2_mul` only. Each
  distinct trace is executed by the scalar decoder. Its guard checks every
  initial register and memory byte read before a write, including the return
  link, addresses and control operands. No host step is permitted inside the
  trace. A match installs only written bytes and registers and adds the
  exact recorded counts. The `pair` binary can retain those traces across the
  two independent initial states. A cold `reuse` replay rebuilds them. The
  guarded replay remains part of the trusted measurement harness.
* [The local path audit](kernels.py) reads the actual compiled instructions.
  It excludes resource and exception exits, checks the link setup of the two
  leaf calls and counts normal return paths. [CountBounds.v](CountBounds.v)
  proves arithmetic implications only. The link from arbitrary guest executions
  to their hypotheses, termination, and a bound on all remaining steps are open.

## Regenerating fixtures, checks and figures

The checked downloads and commits are in [setup.sh](setup.sh). Fetching
the fixtures needs several GB of temporary disk. Downloads, extracted data,
OCaml builds and TeX cache stay under `../../.artifacts/step-data`.
Rocq extraction also requires a working Rocq 9.3, Dune 3.24, Stdlib
and Zarith configuration. A test of this repository does not require
running the high-memory full submission verifier.

```sh
bash setup.sh fixtures
bash setup.sh analysis
bash setup.sh source
export PYTHONPATH="$PWD/../../.artifacts/step-data/pythonlibs"
make check
python3 synthetic.py
python3 check_cpu.py
python3 check_reuse.py
python3 check_pair.py
python3 check_source.py
python3 recheck.py
python3 merkle.py
python3 kernels.py
bash check_rocq.sh
python3 audit.py
```

Use a working copy when regenerating logs since the checks write into
`results/`. Source comparisons use the standalone runner at
[rocq-init-e 847c84a](https://github.com/flamingoponderado/rocq-init-e/tree/847c84a8fb8801c4239af160699d955e37102da5/tools/eest-runner).
The setup script compares the pinned AST, semantics, observation rules,
gas reader, host memory, guest and baseline manifest before building.
The runner's clock counts Pancake ticks. Its extraction and OCaml realizations
are trusted. Independent CPU checks use Unicorn 2.1.4 with a separately
implemented block hook and the same terminal convention.

```sh
python3 exhibits.py
export XDG_CACHE_HOME="$PWD/../../.artifacts/step-data/tex-cache"
../../.artifacts/step-data/tectonic report.tex
mv report.pdf ../pdf-reports/2026-12-14-steps.pdf
```

The first TeX invocation may download packages. All figure PDFs and the
typeset report are included. [exhibits.py](exhibits.py) emits CSVs alongside
the vector figures. The helper for analysis reads the raw timing logs.
It never infers a step count from elapsed host time.

## A fresh two-hour search

Use a fresh benchmark checkout and keep the original `results` directory
elsewhere, for example `/path/to/original/results`. Start with the same
bounded slice, prepare the dependencies above, create a fresh `results`
with `make check`, and run `python3 rerun.py /path/to/original/results`.
The main search refuses to overwrite a log. The helper replays the
additional input batches and launches the follow-ups on the same clock.
`search.py` uses seed 20261214, six workers and a 7,200-second monotonic
deadline. The original main service also had a decimal 6 GB child limit,
swap disabled and private networking. The parent limit covers all workers.
CPU speed and scheduling can alter which jobs finish and the adaptive
queue. Use `replay.py` for a deterministic check of a specific measured input.

`cases.py` builds structural controls and witness variants. `synthetic.py`
builds the six-system-call tests. `combined.py` assembles the signed,
locally generated test transactions and computes the state, transaction,
receipt and access-list commitments. The public test scalar is 1.
No wallet, funded account, RPC endpoint or live chain is involved.
`micro.py` constructs the opcode and signature probes. For the main log
the positional recipe is family, base fixture, count, width, seed. External
IDs use `synthetic.DIRECT`. For the follow-ups, `params` is the complete
constructor input. A user schedule entry consists of repetitions, gas
limit, gas charged and the list of G2 lengths in one transaction.

After the run use `python3 resources.py`, `python3 dataset.py`,
`python3 kernels.py` and `python3 exhibits.py` to audit and export the
fresh rankings. The paper describes the archived run. Replacing the logs
also requires updating the reported numbers. Leave the bounded shell and
stop the temporary anchor with `systemctl --user stop evmfast-anchor.service`.

The final `audit.py` checks facts specific to the archived campaign, including
the gap between the two best inputs. It also checks the calibration crosswalk,
the gas arithmetic and the direct replays. A new search with different
winners can change these expectations. The list cost formula has a separate
validation set in `results/merkle.csv`. Its 112 calibration inputs and the
independent checks are outside the ranked trials.
