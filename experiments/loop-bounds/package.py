"""Build a standalone archive of the experiments and the pinned inputs for audit.py."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile

from replay import HERE, PROJECT

STUDIES = ("README.md", "steps", "bounds", "record", "loop-bounds", "docs", "working-notes", "pdf-reports")
REFERENCE = ("LICENSE", "AGENTS.md", "docs/SUBMISSIONS.md", "theories/Guest/GasLimit.v",
             "theories/InitE/Observations.v", "theories/InitE/SourceSemantics.v")
PREFIX = "evm-fast-loop-bounds/"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=PROJECT)


def package(output):
    subprocess.run([sys.executable, "audit.py"], cwd=HERE, check=True)
    metadata = json.loads((HERE / "evidence/run.json").read_text())
    pin = metadata["pin"]
    paths = ["experiments/" + folder for folder in STUDIES]
    tracked = git("ls-files", "-z", "--", *paths).decode().split("\0")[:-1]
    reference = set(REFERENCE)
    reference.update(p for p in metadata["sha256"] if not p.startswith("experiments/"))
    reference.update(git("ls-tree", "-r", "--name-only", pin, "experiments/compilation").decode().splitlines())
    assert {"experiments/loop-bounds/" + name for name in ("package.py", "report.tex", "assumptions.in", "calculator.html")} <= set(tracked)
    assert "experiments/pdf-reports/2026-12-14-loop-bounds.pdf" in tracked
    header = f"""# evm.fast execution studies

Open [the studies](experiments/README.md), the [latest paper](experiments/pdf-reports/2026-12-14-loop-bounds.pdf) or the [interactive calculator](experiments/loop-bounds/calculator.html).
Run `cd experiments/loop-bounds` and `python3 audit.py` for an offline evidence check.

This is a research archive. It includes a small selection of unchanged reference files from
[the pinned repository](https://github.com/Layr-Labs/evm.fast-rocq/tree/{pin})
for navigation and for the audit, including the ROM. For a fresh Rocq replay, copy only the
`experiments/` directory into a clean checkout of that revision with submodules initialized
and follow the [replay guide](experiments/loop-bounds/README.md). The archive includes the original ROM as a reference. It contains no new submission.
"""
    with zipfile.ZipFile(output, "x", zipfile.ZIP_DEFLATED, compresslevel=7) as bundle:
        bundle.writestr(PREFIX + "README.md", header)
        for name in sorted(reference):
            data = git("show", pin + ":" + name)
            if name in metadata["sha256"]:
                assert hashlib.sha256(data).hexdigest() == metadata["sha256"][name], name
            bundle.writestr(PREFIX + name, data)
        for name in tracked:
            path = PROJECT / name
            assert path.is_file() and not path.is_symlink(), name
            assert path.suffix not in {".glob", ".vo", ".vos", ".vok", ".pyc"}, name
            assert not {"logs", "scratch", "checks", "__pycache__"}.intersection(path.relative_to(PROJECT).parts)
            bundle.write(path, PREFIX + name)
    with zipfile.ZipFile(output) as bundle:
        assert bundle.testzip() is None
        assert len(set(bundle.namelist())) == len(bundle.namelist())
        print(len(bundle.namelist()), "files in", output)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="path for a new zip archive")
    package(cli.parse_args().output)
