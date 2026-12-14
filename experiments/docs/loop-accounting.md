# How to read an execution bound

[Experiments](../) · [General guide](README.md) · [Current proofs](../record/) · [Report](../pdf-reports/2026-12-14-record.pdf)

The source and target clocks measure different things. A Pancake function can perform arithmetic without spending a source tick, while the target still executes instructions. The compiler theorem accounts for this difference. The current task is to bound the number of source ticks in an invocation of `main` on a qualifying input.

## From a call to a block

1. A [proper state](../record/proof/Mapped.v) has the installed code and the ordinary guest memory domain. A bound on a program compares the clock before evaluation with the clock afterwards. An individual callee price excludes the call that enters it.
2. A [finite cost](../record/proof/Meter.v) is enough for any execution that finishes without a source timeout. Exceptions, failed reads, early returns and breaks still require accounting. A handler can itself consume ticks.
3. [Ledger](../record/proof/Ledger.v) adds the prices of consecutive statements and takes the maximum of alternative branches. If a checked rank limits a loop to N entries, the fixed fee includes N times one plus the body's fixed fee. Work in nested unpaid loops still has to be counted.
4. For a loop left open, the fixed fee is zero. Its entry charge is one plus the body's fixed fee. [Stream](../record/proof/Stream.v) follows actual enabled entries with positive clock, including a final turn that exits. [Catalogue](../record/proof/Catalogue.v) composes the prices and visit functions through the installed code. A prepaid function is covered by its existing proof.
5. [MeasuredPhase](../record/proof/MeasuredPhase.v) follows the validation wrappers and exception paths to `run_attempt`. Its prepass has a separate mapped-stride proof. The wrapper cost is nine ticks. [Bridge](../record/proof/Bridge.v) adds the earlier main overhead and the now-bounded request hash.
6. [Weighted](../record/proof/Weighted.v) takes the minimum of three estimates for the same execution. [SlimResult](../bounds/proof/SlimResult.v) converts the resulting source budget b to `5,072,256 × b + 5,186,101` native steps for a matching target halt. The lemma `Dominance.best_possible` shows where this particular conversion crosses the Lean reference.

## A numerical example

Suppose an outer body has five fixed ticks outside one nested loop. The inner body has two fixed ticks. If the outer body is entered four times and the inner body is entered ten times in total, their contribution is bounded by `4 × (1 + 5) + 10 × (1 + 2) = 54` ticks. This includes the entry tick for each turn. The ten inner entries are already a total over the four outer turns.

Paying a callee in advance reduces the list of visits to bound. It can also multiply a generous upper bound by every outer turn. In the [policy table](../record/results/policies.tsv), the `Record` model has the shortest site list and a very large fixed term. The `Tiny` model keeps every loop in the validation callees visible. `Light` prepays eight designated calls and routines priced at most 100,000 ticks. `Loop` uses a larger cutoff and an earlier price table. Their visit counts differ.

The [offline calculator](../record/budget.html) applies the four-class model to block totals. Each field counts loop entries across the whole run. For instance, raising the frame count by one adds 1,367,253 source ticks, whereas one extra entry in the smallest helper class adds 654. The calculator shows how much room remains under the strict Lean cutoff. Its inputs are assumptions to prove.

## What would finish a proof

The [seven-site enumeration](../record/proof/Enumeration.v) concerns the model for a finite score. The [four-class estimate](../record/proof/LayerBound.v) concerns the tighter comparison with Lean. They are separate approaches. Proving a large local cap for each of the seven sites can help with the first while being unusable for the second.

For a new local proof, first decide whether the invariant holds in every proper state or only after checking a caller's inputs. [Allowances](../record/proof/Allowances.v) counts one more than the number of continuing turns on a completed invocation. A pure decreasing rank can bound these turns. For a deterministic traversal with cycles, [Distinct](../record/proof/Distinct.v) proves that a completed walk has no repeated state after erasing the clock. [Potential](../record/proof/Potential.v) combines a non-increasing resource with a bounded index that distinguishes states while the resource is unchanged.

For a new global proof, [Dominance.claim](../record/proof/Dominance.v) asks for one `StageBudget` over the minimum of three weighted estimates. It is enough for a different estimate to win on different inputs. This avoids combining unrelated worst cases. All covered outcomes must be included.
