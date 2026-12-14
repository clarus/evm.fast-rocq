# Bounding live loops

[Experiments](../) · [Study](../loop-bounds/) · [Paper](../pdf-reports/2026-12-14-loop-bounds.pdf) · [Open work](../working-notes/2026-12-14-loop-bounds.md)

## Quantifiers first

The challenge compares a fixed RISC-V image with the guest on each qualifying input. The [filter](../../theories/Guest/GasLimit.v) reads the declared gas limit. It does not bound every gas word loaded by the guest. The covered outcomes include specified rejections. An estimate from the average number of accepted transactions can miss work before an error.

A successful challenge proof must supply one uniform finite `K`. [LayerBound](../record/proof/LayerBound.v) splits the estimate into a fixed cost and four dynamic terms. The [original accounting guide](loop-accounting.md) explains those units. A local price controls the clock spent by one invocation. A visit bound controls how often a piece of code runs. A proof that a call preserves the frame invariant controls what its caller can do next. These facts answer different questions.

## Which states need a proof?

[Seen](../loop-bounds/proof/Seen.v) starts at the real entry of a minimal covered execution. The reachability relation descends into calls, sequences, conditionals, loop bodies, exception handlers and later iterations. [Successor](../loop-bounds/proof/Successor.v) carries a successful evaluator run to subcomputations. Evaluator errors and timeouts cannot produce the covered root result. A guest exception can, so it remains in the proof.

[Population.times](../loop-bounds/proof/Population.v) bounds the number of enabled turns of a given loop at **every live state**, for every truncation depth of the counter. [LoopEntry.all](../loop-bounds/proof/LoopEntry.v) lets the proof start from incoming edges other than the loop's own back edge. [LexicalPlan](../loop-bounds/proof/LexicalPlan.v) and [LexicalScan](../loop-bounds/proof/LexicalScan.v) check where the loop occurs and carry local facts through the owning procedure. The structural search includes other functions to exclude accidental matches.

## How to choose a decreasing quantity

* **Retained allocations.** The guest repeatedly saves and restores heap marks. [HeapFloor](../loop-bounds/proof/HeapFloor.v) threads a lower bound through verified uses of those marks. Each completed transaction iteration retains at least 22,000 bytes. The interval length is 251,658,240 bytes. One extra turn covers an exit that need not pay the allocation. This gives `1 + floor(251658240 / 22000) = 11440`.
* **Polynomial division.** [Euclidean](../loop-bounds/proof/Euclidean.v) works on the six actual buffers used by `fq12_inv`. The next leading word at a fixed degree is determined by the current one and fixed data of the division. A completed fixed-degree segment cannot repeat a key on its path to exit. There are at most `2^256` keys and at most 12 relevant degree levels. The outer and auxiliary loops each have limit 13. This avoids assuming that an unproved field identity holds on arbitrary memory.
* **Nested traversal.** [Spine](../loop-bounds/proof/Spine.v) counts remaining scratch space and already linked records. A push consumes space. A pop consumes depth. RLP encoding uses twice the remaining space plus depth. Witness decoding also charges for unresolved child positions and for changes of mode. These arguments rely on explicit storage or release properties.
* **Frames.** [FrameChain](../loop-bounds/proof/FrameChain.v) sums remaining gas, spilled gas, one unit per frame and a readiness bit. Ordinary execution must make progress. When the dispatcher throws `EvmErr`, the handler can supply the decrease. Child completion must account for gas credited to the parent. [CertificateChain](../loop-bounds/proof/CertificateChain.v) lists the still-missing frame rules. A fresh proof can instead establish [EntryTarget.start](../loop-bounds/proof/EntryTarget.v) directly.

## How to read the residual table

The [residual table](../loop-bounds/results/residual.tsv) numbers each function's loops from one, in syntax-tree preorder. `original_weight` is the Tiny policy's source charge. `charge_per_turn` is in units of the small-loop count after folding in prepaid descendants. Its contribution to the source ceiling is that many units times 654 per actual turn. Multiplying by the transfer slope 5,072,256 gives the corresponding increase in the RISC-V ceiling. A large coefficient alone says nothing about empirical frequency.

[SmallCode](../loop-bounds/proof/SmallCode.v) adds sequential costs and takes the larger branch for the prepaid part. For a known count `n` and body charge `b` the policy can prepay `n × b`. It uses `n ≤ 2^36` and either `n × b ≤ 2^39` or `n` equal to 11,440 or `2^28`. The latter are numeric tests. If the count is unknown or too expensive, each actual iteration pays `b` and the remaining dynamic work in its body. The latter includes any handled exceptions. A large-loop site may therefore have a residual charge for work below it.

[SmallResult.settle](../loop-bounds/proof/SmallResult.v) proves that a fixed reserve plus this residual bounds the original small-loop count, conditional on the frame cap. [MixedLedger](../loop-bounds/proof/MixedLedger.v) keeps actual costs together. [ResidualLimit.sharp](../loop-bounds/proof/ResidualLimit.v) identifies the largest residual budget that works with the particular independent caps used here. That is a threshold in this model. It is not a lower bound on the true worst-case runtime.
