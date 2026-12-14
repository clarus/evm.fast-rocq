"""Check source hashes, import coverage, logs and numerical tables offline."""
import datetime as dt
import gzip
import hashlib
import json
import re
import tempfile
from pathlib import Path
from export import LEAN, read, export, tsv
from replay import HERE, BASE, RECORD, PROJECT, PREFIX, ROM, sources, plan, record, selection


def inventory(modules, parents, prior):
    upstream = set()
    for key in ("core", "inverse", "parents", "study", "final"):
        with gzip.open(HERE / "evidence" / (key + ".txt.gz"), "rt") as inp:
            log = inp.read()
        assert all(term in log for term in ("Exit status: 0", "CONTEXT SUMMARY", "Modules were successfully checked"))
        checked = set(re.findall(r"^Checking library: (\S+)$", log, re.M))
        loaded = set(re.findall(r"^Admitting library: (\S+)$", log, re.M))
        duration = re.search(r"Elapsed .*?\): (\S+)", log)[1]
        print(key, len(checked), "libraries checked,", len(loaded), "loaded,", duration)
        if key in ("parents", "study", "final"):
            expected = modules if key in ("study", "final") else {record.PREFIX + n for n in record.sources()}
            assert expected == checked, (expected - checked, checked - expected)
            assert loaded <= upstream, sorted(loaded - upstream)
        else:
            assert not loaded
        if key != "study":
            upstream.update(checked)
    print("Distinct checked libraries, including repeat replay", len(upstream))
    assert {record.PREFIX + name for name in parents} <= upstream
    assert {"Candidate." + name for name in selection(prior)[0]} <= upstream


def validate():
    run = json.loads((HERE / "evidence/run.json").read_text())
    for name, digest in run["sha256"].items():
        assert hashlib.sha256((PROJECT / name).read_bytes()).hexdigest() == digest, name
    assert run["sha256"]["submission/rom.bin"] == ROM
    assert int(run["comparators"]["lean"]["score"]) // 10000 == LEAN
    assert int(run["comparators"]["rocq"]["score"]) == 10**300
    clock = run["clock"]
    parse = dt.datetime.fromisoformat
    start, end = parse(clock["start_utc"]), parse(clock["end_utc"])
    pauses = [(parse(a), parse(b)) for a,b in clock["excluded_utc"]]
    assert all(start < a < b < end for a,b in pauses) and pauses[0][1] <= pauses[1][0]
    def elapsed(stamp):
        return (stamp-start).total_seconds() - sum(max(0,(min(stamp,b)-a).total_seconds()) for a,b in pauses)
    assert elapsed(end) == clock["duration"] == 21600
    journal = (HERE.parent / "working-notes/2026-12-14-loop-bounds.tsv").read_text().splitlines()
    stamps = []
    for line in journal:
        stamp, seconds, entry = line.split("\t", 2)
        stamps.append(float(seconds))
        assert abs(elapsed(parse(stamp)) - stamps[-1]) < 1 and entry.strip(), line
    assert stamps[0] == 0 and stamps == sorted(stamps) and stamps[-2] < clock["duration"] <= stamps[-1]
    mem = run["cgroup"]
    assert mem["memory.peak"] <= mem["memory.max"] <= 9500000000
    assert mem["memory.swap.max"] == mem["memory.swap.peak"] == mem["events"]["oom_kill"] == 0
    for folder in (BASE, RECORD, HERE):
        index = {path: h for h, path in (line.split() for line in (folder / "sources.sha256").read_text().splitlines())}
        assert set(index) == {str(p.relative_to(folder)) for p in (folder / "proof").glob("*.v")}
        for path, digest in index.items():
            assert hashlib.sha256((folder / path).read_bytes()).hexdigest() == digest, path
    names, parents, prior, _ = plan()
    modules = {PREFIX + n for n in names}
    assert len(modules) == 398
    successful = read()
    assert set(successful) == set(names)
    for name, path in sources().items():
        assert not re.search(r"\b(?:Axiom|Parameter|Admitted|admit|Abort|Conjecture)\b", path.read_text()), name
        assert "Exit status: 0" in successful[name] and "Error:" not in successful[name], name
        assert "bash run.sh compile " + name + '"' in successful[name], name
    inventory(modules, parents, prior)
    objects = tsv(HERE / "evidence/objects.tsv")
    assert len(objects) == len(names) and {r["module"] for r in objects} == set(names)
    assert sum(int(r["trailing_blank_removed"]) for r in objects) == 237
    for row in objects:
        path = HERE / "proof" / (row["module"] + ".v")
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["source_sha256"]
        for field in ("first_vo_sha256", "final_vo_sha256"):
            assert re.fullmatch(r"[a-f0-9]{64}",row[field])
        if row["first_vo_sha256"] != row["final_vo_sha256"]:
            assert row["trailing_blank_removed"] == "1" and row["different_sections"] == "vmlibrary"
        else:
            assert row["different_sections"] == "none"
    queries = [q for q in (HERE / "assumptions.in").read_text().splitlines() if q.startswith("Print Assumptions ")]
    with gzip.open(HERE / "evidence/assumptions.txt.gz","rt") as inp:
        raw = inp.read().replace('Rocq < ','')
        assert 'Error:' not in raw and 'Exit status: 0' in raw
        answers = re.findall(r'^(Closed under the global context|Axioms:\n.*?)(?=\n\n)',raw,re.M|re.S)
        assert len(answers) == len(queries)
    blocks = (HERE / "evidence/assumptions.txt").read_text().strip().split("\n\n")
    assert len(queries) == len(blocks) == 24
    foundations = {
        "ClassicalEpsilon.constructive_indefinite_description",
        "ProofIrrelevance.proof_irrelevance",
        "FunctionalExtensionality.functional_extensionality_dep",
        "PropExtensionality.propositional_extensionality",
        "Classical_Prop.classic",
    }
    for query, block, answer in zip(queries, blocks, answers):
        title, result = block.split("\n", 1)
        assert title == query and "Error:" not in result, title
        assert answer == result
        if result != "Closed under the global context":
            assert result.startswith("Axioms:\n")
            names_used = set(re.findall(r"^(\S+) :", result, re.M))
            assert names_used and names_used <= foundations, (title, names_used - foundations)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        result = export(successful, folder)
        html = (HERE / "calculator.html").read_text()
        constants = json.loads(re.search(r"^const data = (.+);$", html, re.M)[1])
        fields = {"base":"source_base","f":"aggregate_frames","t":"tx","h":"large",
                  "r":"residual_budget","lean":"lean_reference"}
        assert constants == {k:str(result[v]) for k,v in fields.items()}
        paper = (HERE / "report.tex").read_text().replace(r"\,", "")
        for key in ("narrow_K","lean_reference","residual_budget","prepaid","large","aggregate_frames","max_residual"):
            assert str(result[key]) in paper, key
        for figure in re.findall(r"^\\pic\{[^}]+\}\{([^}]+)\}",paper,re.M):
            assert (HERE / "figures" / (figure+".pdf")).read_bytes().startswith(b"%PDF-")
        pdf = HERE.parent/"pdf-reports/2026-12-14-loop-bounds.pdf"
        assert pdf.read_bytes().startswith(b"%PDF-")
        assert sorted(p.name for p in folder.iterdir()) == sorted(p.name for p in (HERE / "results").iterdir())
        for path in folder.iterdir():
            assert path.read_bytes() == (HERE / "results" / path.name).read_bytes(), path
    print(f"All {len(modules)} modules covered. This checks recorded evidence. Use replay.py for a new kernel check.")


if __name__ == "__main__":
    validate()
