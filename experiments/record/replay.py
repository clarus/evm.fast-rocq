"""Build the record experiment on top of the original bounds experiment."""
import argparse
import hashlib
import re
import subprocess as sp
import sys
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
BASE = HERE.parent / "bounds"
sys.path.insert(0, str(BASE))
from rebuild import parsed, selection  # The earlier proof bundle owns the dependency parser.

PREFIX = "Candidate.Round."
ROM = "2ce35ede086b882d8ab68c4b1a1486919a5f4e475cffeaf43b0a85c59f78ce6d"


def sources():
    return {f.stem: f for f in sorted((HERE / "proof").glob("*.v"))}


def imports(path):
    return [f"{ns}.{name}" for ns, group in parsed(path) for name in group.split()]


def plan(roots=()):
    files = sources()
    todo = list(roots or files)
    graph, required = {}, set()
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        required.update(imports(files[name]))
        graph[name] = [n[len(PREFIX):] for n in imports(files[name]) if n.startswith(PREFIX)]
        todo.extend(graph[name])
    prior = sorted(n.split(".")[1] for n in required if n.startswith("Candidate.") and not n.startswith(PREFIX))
    return list(TopologicalSorter(graph).static_order()), prior, required


def verify_objects(names):
    seen = set()
    for name in names:
        path = HERE / "proof" / f"{name}.v"
        glob = path.with_suffix(".glob").read_text()
        expected = {n for n in imports(path) if n.startswith("Candidate.")}
        actual = set(re.findall(r"^R\d+:\d+ (Candidate\.[\w.]+) <> <> lib$", glob, re.M))
        assert actual == expected, (name, expected ^ actual)
        assert {n[len(PREFIX):] for n in actual if n.startswith(PREFIX)} <= seen, name
        assert path.with_suffix(".vo").stat().st_mtime_ns >= path.stat().st_mtime_ns, name
        assert glob.splitlines()[0] == "DIGEST " + hashlib.md5(path.read_bytes()).hexdigest(), name
        seen.add(name)
    print(f"Matched {len(seen)} complete import lists and source digests to the installed objects.")


def checked(*args, output=None, cwd=HERE):
    print(output.name if output else args[0], flush=True)
    if output:
        with output.open("w") as stream:
            sp.run(args, cwd=cwd, stdout=stream, stderr=sp.STDOUT, check=True)
    else:
        sp.run(args, cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=("plan", "deps", "compile", "objects", "check", "incremental", "all"))
    parser.add_argument("--root", nargs="+", help="select one or more proof roots")
    args = parser.parse_args()
    names, prior, required = plan(args.root)
    files = HERE / "checks"
    files.mkdir(exist_ok=True)
    roots = args.root or sorted(names)
    print(f"Selected {len(names)} modules with {len(prior)} direct imports from Candidate.")
    if args.step == "plan":
        print(*names)
        return
    assert hashlib.sha256((PROJECT / "submission/rom.bin").read_bytes()).hexdigest() == ROM
    for folder in (BASE, HERE):
        checked("sha256sum", "--check", "--quiet", "sources.sha256", cwd=folder)
    if args.step in ("deps", "all"):
        base, targets = selection(prior, check=True)
        targets = set(targets)
        for lib in required:
            top, *rest = lib.split(".")
            if top in ("InitE", "Galette"):
                path = Path("theories" if top == "InitE" else "galette-theories", *rest)
                assert (PROJECT / path.with_suffix(".v")).exists(), path
                targets.add(str(path.with_suffix(".vo")))
        checked("bash", "run.sh", "trusted", *sorted(targets), cwd=BASE)
        checked(sys.executable, "rebuild.py", "compile", "--root", *prior, cwd=BASE)
    if args.step in ("compile", "all"):
        for name in names:
            checked("/usr/bin/time", "-v", "bash", "run.sh", "compile", name, output=files / (name + ".log"))
    if args.step in ("compile", "objects", "all", "check", "incremental"):
        verify_objects(names)
    if args.step in ("all", "check", "incremental"):
        flags = [PREFIX + n for n in roots]
        if args.step == "incremental":
            flags = [x for name in sorted(names) for x in ("-norec", PREFIX + name)]
        checked("/usr/bin/time", "-v", "bash", "run.sh", "check", *flags, output=files / (args.step + ".log"))


if __name__ == "__main__":
    main()
