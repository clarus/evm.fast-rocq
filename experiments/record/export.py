"""Extract numerical evidence and a syntactic call graph from this checkout."""
import argparse
import csv
import gzip
import json
import re
from pathlib import Path
from replay import BASE, HERE, PROJECT

SCANS = """Scan Calibrate RlpScan SliceScan HashScan FeeScan FastScan AccessScan
VersionScan EncodeScan MergeScan PrimeScan InverseScan InsertScan SevenScan WideScan""".split()
POLICIES = "Tiny Light Loop Counter Sparse Final Record".split()
PAID = 22318162261196869602080
SLOPE = 5072256
INTERCEPT = 5186101
LEAN = 4742878338226802743171638543342138896
LIMIT = (LEAN - INTERCEPT - 1) // SLOPE
SCALE = (1367253, 233505, 26130, 654)
WIDE_BITS = [448, 640, 640, 448, 352, 128, 272]


def names(module, key):
    body = (BASE / "proof" / f"{module}.v").read_text().split(f"Definition {key} ", 1)[1]
    result = re.findall(r'strlit "(\w+)"', body.split("].", 1)[0])
    assert len(result) == len(set(result)) == 813
    return result


def guest():
    source = (PROJECT / "theories/Guest/Ast.v").read_text()
    ast = dict(re.findall(r"Definition guestFn_(\w+) : decl 64 :=(.*?)(?=\nDefinition)", source, re.S))
    assert len(ast) == 813
    graph = {}
    for fn, body in ast.items():
        edges = re.findall(r'\(strlit "(\w+)"\) \[', body)
        assert len(edges) == body.count("(Call ") + body.count("(DecCall "), fn
        assert set(edges) <= ast.keys()
        graph[fn] = edges
    return graph


def reach(graph, starts, paid=()):
    seen = set()
    todo = list(starts)
    while todo:
        fn = todo.pop()
        if fn not in seen and fn not in paid:
            seen.add(fn)
            todo.extend(graph[fn])
    return seen


def table(folder, name, headers, rows):
    with (folder / f"{name}.tsv").open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(headers)
        writer.writerows(rows)


def read(logs=None):
    if logs:
        return {p.stem: p.read_text() for p in logs.glob("*.log") if (HERE / "proof" / (p.stem + ".v")).exists()}
    with gzip.open(HERE / "evidence/compile.json.gz", "rt") as inp:
        return json.load(inp)


def export(data, folder):
    folder.mkdir(exist_ok=True, parents=True)
    by_name = names("CertificateTable", "planNames")
    by_order = names("FeeTable", "ordering")
    graph = guest()
    assert set(graph) == set(by_name) == set(by_order)
    reachable = reach(graph, ["verify_stateless_new_payload"])
    assert sum(map(len, graph.values())) == 4628
    assert len(reachable) == 720
    rows = {k: re.findall(r"^     = (.+)$", t, re.M) for k, t in data.items()}
    scans = {}
    coverage = []
    for module in SCANS:
        cells = re.findall(r"Some \d+|None", rows[module][-1])
        assert len(cells) == 813, module
        prices = {f: int(c[5:]) for f, c in zip(by_name, cells) if c != "None"}
        scans[module] = prices
        coverage.append((module, len(prices), len(reachable & prices.keys()),
                         "conditional" if module in ("SevenScan", "WideScan") else "proved"))
    assert coverage[-3][2] == 656
    assert coverage[-2][2] == coverage[-1][2] == 720
    table(folder, "coverage", ["module", "guest_813", "validation_720", "status"], coverage)
    table(folder, "functions", ["name", "in_validation"] + SCANS,
          ([f, int(f in reachable)] + [scan.get(f, "NA") for scan in scans.values()] for f in by_name))
    once = set(re.findall(r'strlit "(\w+)"', (HERE / "proof/Board.v").read_text().split("Definition chosen")[0]))
    assert len(once) == 8
    seeds = {
        "Tiny": set(),
        "Light": {f for f, b in scans["MergeScan"].items() if b <= 100000 or f in once},
        "Loop": {f for f, b in scans["EncodeScan"].items() if b <= 20000000000000 or f in once},
        "Counter": set(scans["EncodeScan"]),
        "Sparse": set(scans["InverseScan"]),
        "Final": set(scans["InverseScan"]),
        "Record": set(scans["InsertScan"]) | {"merkleize", "merkleize_progressive"},
    }
    policy_table = []
    weights = []
    seven = []
    for policy in POLICIES:
        ceiling, vector = rows[policy + "Weights"]
        ceiling = int(ceiling)
        raw = re.findall(r"\[([\d; ]*)\]", vector)
        assert len(raw) == 813
        sites = {f: [int(x) for x in re.findall(r"\d+", s)] for f, s in zip(by_order, raw)}
        live = reach(graph, graph["run_attempt"], seeds[policy])
        assert max(max(v, default=0) for v in sites.values()) == ceiling
        owners = {f for f in live if any(sites[f])}
        charges = sum(sum(x > 0 for x in sites[f]) for f in owners)
        for f, entries in sites.items():
            for i, w in enumerate(entries, 1):
                weights.append((policy, f, i, w, int(f in live)))
                if policy == "Record" and w:
                    assert f in live
                    seven.append((f, i, w))
        ticks = int(rows[policy + "Dispatch"][0])
        base = PAID + 9 + ticks
        script = (HERE / "proof" / (policy + "Count.v")).read_text()
        raw = re.search(r"Definition limit := ([0-9^]+)\.", script)[1]
        cap = 2 ** int(raw[2:]) if raw.startswith("2^") else int(raw)
        price = int(rows[policy + "Count"][0])
        assert price == SLOPE * (base + cap * ceiling) + INTERCEPT
        assert price < 10**295
        if price < LEAN:
            assert cap == (LIMIT - base) // ceiling
        policy_table.append((policy, len(owners), charges, base, ceiling, raw, price, int(price < LEAN)))
    table(folder, "policies", ["model", "owners", "active_sites", "fixed", "max_weight",
                                "hypothetical_cap", "conditional_K", "beats_lean_if_proved"], policy_table)
    table(folder, "weights", ["model", "owner", "preorder", "weight", "on_open_path"], weights)
    assert [(owner, position) for owner, position, weight in seven] == [
        ("htab_truncate", 1), ("_mpt_delete_node_body", 2), ("fq12_inv", 1), ("fq12_inv", 2),
        ("_node_rlp_fill", 1), ("_decode_witness_node_body", 1), ("run_frames", 1),
    ]
    table(folder, "remaining", ["owner", "preorder", "weight", "wide_cap_bits"],
          [(*row, bits) for row, bits in zip(seven, [448, 640, 128, 272, 640, 448, 352])])
    fixed, price = map(int, rows["LayerBound"])
    assert fixed == policy_table[0][3]
    results = {"lean_K": LEAN, "source_limit": LIMIT, "closest_K": SLOPE*LIMIT + INTERCEPT,
               "layered_fixed": fixed, "charges": SCALE, "policies": {}}
    for model, caps, k in [("LayerBound", [77, 77, 83, 89], price), ("Routes", [40, 32, 48, 64], int(rows["Routes"][0]))]:
        amounts = [w * 2**n for w, n in zip(SCALE, caps)]
        assert SLOPE * (fixed + sum(amounts)) + INTERCEPT == k < LEAN
        results["policies"][model] = dict(cap_bits=caps, contributions=amounts, conditional_K=k)
    for scan, model, bits in [("SevenScan", "LocalClaim", [192] * 7), ("WideScan", "WideClaim", WIDE_BITS)]:
        debit, k = map(int, rows[model])
        assert debit == 1 + scans[scan]["verify_stateless_new_payload"]
        assert k == SLOPE * (PAID + debit) + INTERCEPT < 10**295
        results["policies"][model] = dict(cap_bits=bits, validation_debit=debit, conditional_K=k)
    (folder / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    print("Cross-checked 813 guest functions, 720 validation functions and all conditional prices.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--logs", type=Path, help="directory with fresh compile logs")
    cli.add_argument("--output", type=Path, default=HERE / "results")
    args = cli.parse_args()
    export(read(args.logs), args.output)
