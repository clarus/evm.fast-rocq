"""Exercise the calculator in a local Chromium browser. Pass the executable path."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
result = json.loads((HERE / "results/results.json").read_text())
edge = (result["source_limit"] - result["layered_fixed"]) // result["charges"][0]
expected = [str(result["policies"][key]["conditional_K"]) for key in ("LayerBound", "Routes")]
expected += [str(result["layered_fixed"] * 5072256 + 5186101), str(result["lean_K"])]
test = r"""
<script>
const expected = EXPECTED;
function check(ok, label) {if(!ok) throw Error(label)}
function raw(id){return get(id).textContent.replaceAll(",", "")}
check(raw("target")===expected[0], "paper result");
check(raw("reference")===expected[3], "reference");
check(document.documentElement.scrollWidth <= window.innerWidth, "overflow");
document.querySelector('[data-preset="Routes"]').click();
check(raw("target")===expected[1], "small caps");
document.querySelector('[data-preset="zero"]').click();
check(raw("target")===expected[2], "zero");
function first(x) {
 const field = get("count0");
 field.value=x;
 field.dispatchEvent(new Event("input",{bubbles:true}));
}
for (const x of ["", "-1", "3,4","1.5","2e30","5".repeat(301)]){
 first(x);check(raw("target")==="—", "invalid value");
}
first("9,007,199,254,740,993");
check(BigInt(raw("ticks")) === BASEn + 1367253n*9007199254740993n, "precision");
first("EDGE");
check(get("result").dataset.kind==="low", "last affordable");
first("NEXT");
check(get("result").dataset.kind==="high","over budget");
document.documentElement.dataset.verified="yes";
</script>
"""
test = test.replace("EXPECTED", json.dumps(expected)).replace("BASE", str(result["layered_fixed"]))
test = test.replace("EDGE", str(edge)).replace("NEXT", str(edge + 1))
with tempfile.TemporaryDirectory() as tmp:
    page = Path(tmp) / "test.html"
    page.write_text((HERE / "budget.html").read_text().replace("</body>", test + "</body>"))
    for size in ["1200,1000", "390,840"]:
        run = subprocess.run([sys.argv[1], "--headless", "--no-first-run", "--disable-background-networking",
                              "--disable-gpu", "--user-data-dir=" + tmp + "/profile", "--window-size=" + size,
                              "--dump-dom", page.as_uri()], capture_output=True, text=True, timeout=40, check=True)
        assert 'data-verified="yes"' in run.stdout.split("<head>")[0], (size, run.stderr[-1200:])
        print("Calculator passed at", size)
