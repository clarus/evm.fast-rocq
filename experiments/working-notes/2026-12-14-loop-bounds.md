# Six further hours on reachable guest loops

[Study](../loop-bounds/) · [Journal](2026-12-14-loop-bounds.tsv) · [Paper](../pdf-reports/2026-12-14-loop-bounds.pdf) · [Evidence](../loop-bounds/evidence/run.json)

The study started at local commit `06f2b5c`. The earlier conditional ceiling already beat the Lean reference, so the main objective was to discharge its premises. We kept a second proof path open for a first finite Rocq result. Neither path closed. No submission was sent.

## Time and resources

The proof clock started at 15:48:47.629675 UTC on 14 December 2026. Setup and the final checks, paper and packaging were outside the timed interval. The local monotonic timer deducted 510 seconds around the tracker interruption and 1,320 seconds around a later gap before continuation. After the tracker showed a blocked status, local compilation remained available. The [run record](../loop-bounds/evidence/run.json) has the exact accounting intervals. The six-hour mark fell at 22:19:17.629675 UTC. The final journal marker is a few seconds later. Recursive dependency checks ran concurrently with development.

The cgroup limit was 9,499,996,160 bytes with swap disabled. The recorded peak was 8,071,499,776 bytes. Four groups of kernel checks were used to avoid repeating the same compiler proofs. The two recursive groups checked 906 and 605 libraries with overlap. The following two groups checked 321 earlier and 398 new study modules, respectively. After normalizing whitespace we rebuilt the affected files and repeated the last check over the full 398-module list.

## What changed during the run

| Approximate active time | Result |
| --- | --- |
| 0–45 min | The transaction budget became unconditional. The first frame contracts distinguished ordinary progress, an exception and child completion. |
| 45–110 min | Stack, jump, gas and copy effects. The polynomial proof closed the outer and inner loops and the quotient reset loop. |
| 110–185 min | Derived traversal bounds for truncation, deletion, RLP encoding and witness decoding. Reduced them to explicit footprint and release conditions. |
| 185–245 min | Verified refund arithmetic, child completion under local contracts, the root setup and all 11 large-loop caps. |
| 245–315 min | Strengthened the retained heap bound to 11,440 turns. Integrated arithmetic workspaces, memory expansion and memory handlers. |
| 315–360 min | Derived a residual table, reduced prologue obligations, checked address masking and account fees, integrated both conditional certificates and tested removal of each open hypothesis. |

## Next proof work

1. **Establish the frame invariant at a real root.** Use [RootInputs](../loop-bounds/proof/RootInputs.v) and [RootPrefix](../loop-bounds/proof/RootPrefix.v). The declared limit is insufficient on its own. Connect the gas loaded from a message and any spill to the execution path that supplied it. Maintain separation of frame records, stack, active memory, temporary areas and journal targets. If the proposed rules overquantify over states, specialize the contracts to the reached caller while retaining both result classes.
2. **Close the shared transitions.** [AccountMap](../loop-bounds/proof/AccountMap.v) leaves 13 general handlers plus bounded `LOG`. [NativeDispatch](../loop-bounds/proof/NativeDispatch.v) leaves 17 precompiles for root effects. The list includes functions whose clock prices are already known. [FinishAction](../loop-bounds/proof/FinishAction.v) still needs creation, rollback, output, logging and release effects. Prove these over the same invariant.
3. **Attack the residual by repeated work.** Start with [the table](../loop-bounds/results/residual.tsv) and the number of invocations per block. The largest coefficient belongs to `_node_rlp_fill`. Its conditional traversal cap alone does not bound the number of invocations. Try a shared potential across updates to the same trie and across successive state-root computations. Keep the actual joint charge when a large cost excludes another large cost.
4. **For a first finite result**, establish [PoolRelease.restored](../loop-bounds/proof/PoolRelease.v). Its isolated impact is the greatest in the [ablation table](../loop-bounds/results/frontier.tsv). The four other open conditions still matter. The final validation scan returned no price whenever any one was omitted.

## Limitations

The polynomial argument uses a deterministic transition on a 256-bit coefficient. Field correctness could give a far smaller bound. The residual weights are conservative proof charges. They do not predict which functions dominated the measured runs. No minimality claim follows from a missing result in a particular static analysis.
