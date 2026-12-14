# evm.fast experiments

We study the maximum number of RISC-V steps needed by the fixed software guest. The current [challenge](../theories/InitE/Challenge.v) covers both acceptance and some rejections. Our measurements and local Rocq proofs live here. The official submission remains separate.

| Study | How to reproduce | Run notes | Paper |
| --- | --- | --- | --- |
| Search for costly blocks | [Step counter](steps/) | [Two-hour search](working-notes/2026-12-14-steps.md) | [Where the RISC-V steps go](pdf-reports/2026-12-14-steps.pdf) |
| Bound execution in Rocq | [Proof library](bounds/) | [Eight-hour proof run](working-notes/2026-12-14-bounds.md) | [Proving a step bound for evm.fast](pdf-reports/2026-12-14-bounds.pdf) |
| Four-hour record attempt | [Loop bounds](record/) | [Proof advances and open cases](working-notes/2026-12-14-record.md) | [Bounding the cost of a block](pdf-reports/2026-12-14-record.pdf) |

**Current result.** Request hashing now has a proved source-clock ceiling. Seven loop sites remain in the approach to a finite score. The tighter comparison with Lean uses [weighted loop counts](docs/loop-accounting.md) and still needs a uniform proof. Explore the proposed limits with the [offline calculator](record/budget.html).

Start with the [general documentation](docs/) for the units, proof obligations and how the studies relate. See [working notes](working-notes/) for the latest open problems and [PDF reports](pdf-reports/) for the papers and their LaTeX sources.

The upstream [compilation experiments](compilation/) measure register allocation and lookup during compilation. They concern the cost of building code. Our step counter measures the execution of the resulting ROM.
