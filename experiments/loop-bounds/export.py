"""Reproduce the numeric tables from Rocq output and the pinned guest AST."""
import argparse
import csv
import gzip
import json
import re
from pathlib import Path
from replay import BASE, HERE, PROJECT, RECORD, sources

PAID = 22318162261196869602080
SLOPE = 5072256
INTERCEPT = 5186101
LEAN = 4742878338226802743171638543342138896
LIMIT = (LEAN - INTERCEPT - 1) // SLOPE
SCALE = (1367253, 233505, 26130, 654)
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



def tsv(path):
    with path.open() as inp:
        return list(csv.DictReader(inp, delimiter="\t"))


def strings(path, key):
    text = (HERE / "proof" / (path + ".v")).read_text().split("Definition " + key, 1)[1]
    return re.findall(r'strlit "(\w+)"', text.split("].", 1)[0])


def export(data, folder):
    folder.mkdir(exist_ok=True, parents=True)
    by_name = names("CertificateTable", "planNames")
    by_order = names("FeeTable", "ordering")
    graph = guest()
    validation = reach(graph, ["verify_stateless_new_payload"])
    assert len(validation) == 720 and set(by_name) == set(graph) == set(by_order)
    assert set(data) == set(sources())
    rows = {k: re.findall(r"^     = (.+)$", t, re.M) for k, t in data.items()}

    def numbers(name, line=0):
        return list(map(int, re.findall(r"\d+", rows[name][line])))

    old = {r["name"]: r["InsertScan"] for r in tsv(RECORD / "results/functions.tsv")}
    vector = re.findall(r"Some \d+|None", rows["Unconditional"][1])
    assert len(vector) == len(by_name)
    now = {f: int(c[5:]) for f, c in zip(by_name, vector) if c != "None"}
    previous = {f for f in old if old[f] != "NA"}
    assert len(previous) == 729 and previous <= set(now)
    assert len(now) == 745 and numbers("Unconditional") == [745, now["fq12_inv"]]
    table(folder, "fees", ["function", "in_validation", "previous", "live", "newly_priced"],
          ([f, int(f in validation), old[f], now.get(f, "NA"), int(f in now and f not in previous)] for f in by_name))

    flags = re.findall(r"Eval vm_compute in \(row \(mask ([a-z ]+)\)\)", (HERE / "proof/Frontier.v").read_text())
    assert len(rows["Frontier"]) == len(flags) == 12
    frontier = []
    for i, mask in enumerate(flags):
        vector = [int(x == "true") for x in mask.split()]
        vals = numbers("Frontier", i)
        assert len(vector) == 5 and (len(vals) == 2) == all(vector)
        frontier.append(vector + [vals[0], vals[1] if all(vector) else "NA"])
    table(folder, "frontier", ["trim", "prune", "fill", "witness", "frames", "priced", "validation_debit"], frontier)
    assert frontier[0][-2] == 745 and frontier[-1][-2] == 794

    original = tsv(RECORD / "results/weights.tsv")
    charges = re.findall(r"\[([\d; ]*)\]", rows["SmallResult"][-1])
    assert len(charges) == len(by_order)
    prices = {f: list(map(int, re.findall(r"\d+", v))) for f, v in zip(by_order, charges)}
    residual = []
    for r in original:
        if r["model"] != "Tiny" or r["on_open_path"] != "1":
            continue
        i, f = int(r["preorder"]), r["owner"]
        v = prices[f][i-1]
        if v:
            residual.append([f, i, int(r["weight"]), v])
    residual.sort(key=lambda r: (-r[-1], r[0], r[1]))
    assert len(residual) == 165 and len({r[0] for r in residual}) == 96
    assert sum(map(len, prices.values())) == sum(r["model"] == "Tiny" for r in original)
    table(folder, "residual", ["function", "preorder", "original_weight", "charge_per_turn"], residual)

    handlers = strings("OpIndex", "names")
    missing = strings("AccountMap", "pending")
    assert len(set(handlers)) == 87 and len(missing) == 13 and set(missing) < set(handlers)
    def status(f):
        if f == "op_log":
            return "open, argument 0..4"
        if f == "op_push":
            return "derived under shared rules, argument 0..32"
        if f in missing:
            return "open"
        return "derived under shared rules"
    table(folder, "handlers", ["function", "contract"], ([f, status(f)] for f in handlers))
    native = strings("NativeDispatch", "pending")
    assert len(native) == 17 and set(graph["run_precompile"]) == set(native + ["pre_identity"])
    table(folder, "precompiles", ["function", "root_effect"],
          ([f, "open" if f in native else "proved"] for f in graph["run_precompile"]))

    f, h, k = numbers("HeavyClaim")
    tx, fuel = 1 + (2952790016 - 2701131776) // 22000, 2**28
    assert tx == 11440 and f == (tx+6)*fuel and h < 2**83
    fixed = 22318162261198815035995
    prepaid, residual_budget = numbers("SmallResult")
    assert prepaid + residual_budget == 2**89
    source = [fixed] + [x*y for x,y in zip(SCALE, (f, tx, h, 2**89))]
    units = [SLOPE*x for x in source] + [INTERCEPT]
    assert sum(units) == k < LEAN
    table(folder, "layers", ["term", "allowance", "coefficient", "source_clock", "riscv_steps"],
          zip(["fixed", "frames", "transactions", "large", "small", "intercept"],
              [1, f, tx, h, 2**89, "NA"], [fixed, *SCALE, "NA"], source + ["NA"], units))
    base, amount, limit, slack = numbers("MixedLedger")
    prior, budget, last, next_k = numbers("ResidualLimit")
    assert fixed + 654*prepaid == base and prior == sum(source[1:4])
    assert amount == prior + 654*residual_budget and limit == LIMIT-base and slack == limit-amount
    assert budget == (limit-prior)//654 and last == (base+prior+654*budget)*SLOPE+INTERCEPT
    assert last < LEAN <= next_k == last+654*SLOPE
    debit, wide = map(int, rows["LoopPrice"])
    assert debit == frontier[-1][-1] and wide == SLOPE*(PAID+debit)+INTERCEPT < 10**295
    start = SLOPE*(fixed + sum(x * 2**y for x,y in zip(SCALE, [77,77,83,89]))) + INTERCEPT
    result = dict(lean_reference=LEAN, starting_K=start, narrow_K=k, wide_K=wide,
                  tx=tx, local_frames=fuel, aggregate_frames=f, large=h, small=2**89,
                  prepaid=prepaid, residual_budget=residual_budget, max_residual=budget,
                  K_at_max=last, K_one_more=next_k, source_base=base, mixed_limit=limit,
                  mixed_amount=amount, mixed_slack=slack, guest=len(now), validation=len(validation & now.keys()),
                  added=sorted(set(now)-previous), inverse=now["fq12_inv"], witness=numbers("WitnessBound")[1],
                  new_record=False)
    (folder / "summary.json").write_text(json.dumps(result, indent=2)+"\n")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--logs", type=Path, help="directory with the replayed compiler output")
    cli.add_argument("--output", type=Path, default=HERE / "results")
    opts = cli.parse_args()
    print(json.dumps(export(read(opts.logs), opts.output), indent=2))
