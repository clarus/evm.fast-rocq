"""Check source hashes, import coverage, logs and numerical tables offline."""
import datetime as dt
import gzip
import hashlib
import json
import re
import tempfile
from pathlib import Path
from export import LEAN, read, export
from replay import HERE, BASE, PROJECT, PREFIX, ROM, sources, plan, selection


def validate():
    run = json.loads((HERE / "evidence/run.json").read_text())
    for name, digest in run["sha256"].items():
        assert hashlib.sha256((PROJECT / name).read_bytes()).hexdigest() == digest, name
    assert run["sha256"]["submission/rom.bin"] == ROM
    assert int(run["comparators"]["lean"]["score"]) // 10000 == LEAN
    assert int(run["comparators"]["rocq"]["score"]) == 10**300
    clock = run["clock"]
    assert (dt.datetime.fromisoformat(clock["end_utc"]) -
            dt.datetime.fromisoformat(clock["start_utc"])).total_seconds() == clock["duration"] == 14400
    journal = (HERE.parent / "working-notes/2026-12-14-record.tsv").read_text().splitlines()
    elapsed = []
    for line in journal:
        stamp, seconds, entry = line.split("\t", 2)
        since_start = dt.datetime.fromisoformat(stamp) - dt.datetime.fromisoformat(clock["start_utc"])
        elapsed.append(float(seconds))
        assert abs(since_start.total_seconds() - elapsed[-1]) < 1 and entry.strip(), line
    assert elapsed[0] == 0 and elapsed == sorted(elapsed) and elapsed[-2] < clock["duration"] <= elapsed[-1]
    mem = run["cgroup"]
    assert mem["memory.peak"] <= mem["memory.max"] <= 9500000000
    assert mem["memory.swap.max"] == mem["events"]["oom_kill"] == 0
    for folder in (BASE, HERE):
        index = {path: h for h, path in (line.split() for line in (folder / "sources.sha256").read_text().splitlines())}
        assert set(index) == {str(p.relative_to(folder)) for p in (folder / "proof").glob("*.v")}
        for path, digest in index.items():
            assert hashlib.sha256((folder / path).read_bytes()).hexdigest() == digest, path
    names, prior, _ = plan()
    modules = {PREFIX + n for n in names}
    assert len(modules) == 321
    successful = read()
    assert set(successful) == set(names)
    for name, path in sources().items():
        assert not re.search(r"\b(?:Axiom|Parameter|Admitted|admit|Abort|Conjecture)\b", path.read_text()), name
        assert "Exit status: 0" in successful[name] and "Error:" not in successful[name], name
        assert "bash run.sh compile " + name + '"' in successful[name], name
    queries = [q for q in (HERE / "assumptions.in").read_text().splitlines() if q.startswith("Print Assumptions ")]
    blocks = (HERE / "evidence/assumptions.txt").read_text().strip().split("\n\n")
    assert len(queries) == len(blocks) == 9
    foundations = {
        "ClassicalEpsilon.constructive_indefinite_description",
        "ProofIrrelevance.proof_irrelevance",
        "FunctionalExtensionality.functional_extensionality_dep",
        "PropExtensionality.propositional_extensionality",
        "Classical_Prop.classic",
    }
    for query, block in zip(queries, blocks):
        title, result = block.split("\n", 1)
        assert title == query and "Error:" not in result, title
        if title == "Print Assumptions Enumeration.sites.":
            assert result == "Closed under the global context"
        else:
            assert result.startswith("Axioms:\n")
            names_used = set(re.findall(r"^(\S+) :", result, re.M))
            assert names_used and names_used <= foundations, (title, names_used - foundations)
    upstream = set()
    for key in ("core", "inverse", "round"):
        with gzip.open(HERE / "evidence" / (key + ".txt.gz"), "rt") as inp:
            log = inp.read()
        assert all(term in log for term in ("Exit status: 0", "CONTEXT SUMMARY", "Modules were successfully checked"))
        checked = set(re.findall(r"^Checking library: (\S+)$", log, re.M))
        loaded = set(re.findall(r"^Admitting library: (\S+)$", log, re.M))
        duration = re.search(r"Elapsed .*?\): (\S+)", log)[1]
        print(key, len(checked), "libraries checked,", len(loaded), "loaded,", duration)
        if key == "round":
            assert modules == checked, (modules - checked, checked - modules)
            assert loaded <= upstream, sorted(loaded - upstream)
        else:
            assert not loaded
            upstream.update(checked)
    assert {"Candidate." + name for name in selection(prior)[0]} <= upstream
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        export(successful, folder)
        assert sorted(p.name for p in folder.iterdir()) == sorted(p.name for p in (HERE / "results").iterdir())
        for path in folder.iterdir():
            assert path.read_bytes() == (HERE / "results" / path.name).read_bytes(), path
    print(f"All {len(modules)} modules covered. This checks recorded evidence. Use replay.py for a new kernel check.")


if __name__ == "__main__":
    validate()
