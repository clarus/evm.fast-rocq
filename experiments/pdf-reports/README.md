# PDF reports

[Experiments](../) · [General documentation](../docs/) · [Working notes](../working-notes/)

| 14 December 2026 | Source | Figures |
| --- | --- | --- |
| [Where the RISC-V steps go](2026-12-14-steps.pdf) | [LaTeX](../steps/report.tex) | [Plot script](../steps/exhibits.py) |
| [Proving a step bound for evm.fast](2026-12-14-bounds.pdf) | [LaTeX](../bounds/report.tex) | [Plot script](../bounds/figures.py) |
| [Bounding the cost of a block](2026-12-14-record.pdf) | [LaTeX](../record/report.tex) | [Plot script](../record/figures.py) |
| [From loop visits to a block bound](2026-12-14-loop-bounds.pdf) | [LaTeX](../loop-bounds/report.tex) | [Plot script](../loop-bounds/figures.py) |

The PDFs here are the published copies for the local experiments. The LaTeX and vector figures stay beside each study's data. To typeset all four papers using the existing figures, run the following from the repository root with Tectonic 0.17.0 on PATH.

```sh
for study in steps bounds record loop-bounds; do
  (cd "experiments/$study" && tectonic report.tex &&
    mv report.pdf "../pdf-reports/2026-12-14-$study.pdf") || exit 1
done
```

The first invocation can download TeX packages. With a populated cache, pass `--only-cached` to build offline. The [steps](../steps/README.md), [bounds](../bounds/README.md), [record](../record/README.md) and [loop-bounds](../loop-bounds/README.md) guides cover plot regeneration and dependencies.
