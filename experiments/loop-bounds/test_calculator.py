"""Exercise the calculator in a local Chromium browser. Pass the executable path."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
d = json.loads((HERE / "results/summary.json").read_text())
expected = {k:str(d[k]) for k in ("narrow_K","max_residual","K_at_max","K_one_more","large","residual_budget")}
test = r"""
<script>
const expected = EXPECTED;
function check(ok, label) {if(!ok) throw Error(label)}
function raw(id){return get(id).textContent.replaceAll(",", "")}
function enter(id,v) {get(id).value=v;get(id).dispatchEvent(new Event("input",{bubbles:true}))}
check(document.documentElement.scrollWidth <= innerWidth,"layout");
check(raw("k")===expected.narrow_K,"paper K");
check(raw("limit")===expected.max_residual,"maximum");
get("best").click();
check(raw("k")===expected.K_at_max && get("result").dataset.kind==="low","sharp lower");
get("over").click();
check(raw("k")===expected.K_one_more && get("result").dataset.kind==="high","sharp upper");
get("zero").click();
const floor=BigInt(raw("k"));
enter("h","9,007,199,254,740,993");
check(BigInt(raw("k"))===floor+5072256n*26130n*9007199254740993n,"precision");
enter("r","1");
check(BigInt(raw("k"))===floor+5072256n*26130n*9007199254740993n+3317255424n,"marginal");
for(const v of ["", "-1", "3,4","1.5","2e30","5".repeat(101)]){
 enter("h",v);
 check(raw("k")==="—" && get("best").disabled,"invalid");
}
enter("h","9".repeat(100));
check(get("best").disabled && get("point").style.display==="none","off chart");
check(document.documentElement.scrollWidth <= innerWidth,"long number layout");
get("paper").click();
enter("rslider","50");
check(get("rslider").value==="50" && value("r")===BigInt(expected.residual_budget)/2n,"slider");
check(value("h")===BigInt(expected.large),"fixed other value");
get("paper").click();
check(raw("k")===expected.narrow_K,"restore");
document.documentElement.dataset.verified="yes";
</script>
""".replace("EXPECTED", json.dumps(expected))
with tempfile.TemporaryDirectory() as tmp:
    page = Path(tmp) / "test.html"
    page.write_text((HERE / "calculator.html").read_text().replace("</body>", test + "</body>"))
    for size in ["1200,1000", "390,840"]:
        run = subprocess.run([sys.argv[1], "--headless", "--no-first-run", "--disable-background-networking",
                              "--disable-gpu", "--user-data-dir=" + tmp + "/profile", "--window-size=" + size,
                              "--dump-dom", page.as_uri()], capture_output=True, text=True, timeout=40, check=True)
        assert 'data-verified="yes"' in run.stdout.split("<head>")[0], (size, run.stderr[-1200:])
        print("Calculator passed at", size)
