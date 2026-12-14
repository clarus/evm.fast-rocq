# Measuring and bounding execution

[Experiments](../) · [Run notes](../working-notes/) · [Reports](../pdf-reports/)

## What counts as a bound

The [Rocq statement](../../theories/InitE/Challenge.v) fixes the input domain. The [declared gas limit](../../theories/Guest/GasLimit.v) must be at most 200,000,000, the source must terminate and its outcome must be [covered](../../theories/InitE/Observations.v). Do not assume an additional input size limit, a valid Ethereum block or acceptance.

For a finite claim, every qualifying input must have a matching target halt within **K** steps. Acceptance requires equality of all 65,536 output bytes. Covered rejections have a different matching rule. Keep the two classes separate when measuring or proving a maximum. One bound for the challenge must cover both.

| Quantity | What it measures | Where to inspect it |
| --- | --- | --- |
| Gas | EVM charges and the declared input filter | [Gas reader](../../theories/Guest/GasLimit.v) |
| Source ticks | Clock consumed by the Pancake evaluator | [Source semantics](../../theories/InitE/SourceSemantics.v) and [phase accounting](../bounds/proof/Profile.v) |
| Target steps | Clock needed by the RISC-V evaluator for a matching halt | [Challenge](../../theories/InitE/Challenge.v) and [instrumented runner](../steps/runner.cpp) |
| Wall time | Host time spent searching or verifying | [Search log](../steps/results/progress.jsonl) and [scoring rules](../../AGENTS.md) |

## From a profile to a proof

1. **Attribute the work.** Split a block into entry, decoding, hashing, validation and output. Within validation, follow transactions and system calls into the EVM and individual routines. An inclusive function count contains its callees. Sum the exclusive column to avoid double counting.
2. **Bound the frequency and cost separately.** A nearly exact price for a single return path still needs a bound on visits, an argument for exceptional exits and a price for the rest of the run. The [step study](../steps/) tests these decompositions on concrete inputs.
3. **Account for compilation.** The [Rocq transfer](../bounds/proof/SlimResult.v) converts a uniform source budget to a target budget for the issued ROM. [Phase composition](../bounds/proof/SlimScore.v) lets a proof bound the sum of two clock drops on the same execution. This avoids combining worst cases from incompatible inputs.
4. **Check the claim.** A measurement suggests a lower bound. A theorem conditional on visits or a source budget is useful only with its premises stated. A local kernel check establishes a proof in its recorded environment. Only the [official verifier](../../docs/SUBMISSIONS.md) determines whether a package earns a score.

[How to read an execution bound](loop-accounting.md) introduces the four classes of loop visits. [Bounding live loops](live-loops.md) explains how the next study accounts for rejected transactions, revisits after exceptions, polynomial inversion, and the remaining conditions on the frame loop and the block as a whole.

## Reproducing and extending the studies

Use the [step replay guide](../steps/README.md) for a single fixture, profile checks or a fresh search. Use the [Rocq guide](../bounds/README.md) for a quick evidence audit or a fresh kernel replay. The [record attempt](../record/) and [live loop bounds](../loop-bounds/) build on those results. Each study records its pinned revisions, dependencies and Linux memory limits. Preserve original logs when rerunning a search.

Keep code, proof sources, replay commands, data and figure sources with their study. Put reusable explanations here. Record dated observations, failed attempts, pending proof obligations and links to evidence in [working notes](../working-notes/). Export the finished PDFs to [pdf-reports](../pdf-reports/) and update the [index](../README.md).
