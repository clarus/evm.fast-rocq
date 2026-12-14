"""Rebuild the paper's vector figures from the audited tables and earlier traces."""
import csv
import json
import math
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

ROOT = Path(__file__).resolve().parent
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
DATA = ROOT / "results"
STEPS = ROOT.parent / "steps"
INK = "#162F46"
GRAY = "#476477"
TEAL = "#00766F"
MINT = "#DAEFEB"
BLUE = "#325B97"
FAINT = "#EDF3F7"
RUST = "#A94920"
SAND = "#F9EADF"
LINE = "#CBD8E0"
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9, "pdf.fonttype": 42, "text.color": INK,
    "xtick.color": GRAY, "ytick.color": GRAY, "axes.labelcolor": GRAY, "axes.edgecolor": LINE,
    "axes.spines.top": False, "axes.spines.right": False, "axes.spines.left": False,
    "xtick.major.size": 0, "ytick.major.size": 0, "axes.axisbelow": True,
    "grid.color": LINE, "grid.linewidth": .65,
})


def table(name):
    with (DATA / (name + ".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def trace(name):
    return json.loads((STEPS / "winners" / (name + ".json")).read_text())["steps"]


def canvas(height):
    fig = plt.figure(figsize=(6.55, height))
    ax = fig.add_axes((0, 0, 1, 1))
    ax.axis("off")
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    return fig, ax


def save(fig, name):
    fig.savefig(FIG / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def note(ax, x, y, msg, color=INK, bold=False, align="left", size=9):
    ax.text(x, y, msg, va="center", ha=align, color=color, size=size, weight="bold" if bold else "normal")


def tile(ax, x, y, width, height, face, label, detail, color=INK):
    ax.add_patch(FancyBboxPatch((x, y), width, height, boxstyle="round,pad=0.005,rounding_size=0.017",
                                linewidth=0, facecolor=face, mutation_aspect=1.6))
    note(ax, x + width/2, y + .65*height, label, color, True, "center", 9.1)
    note(ax, x + width/2, y + .30*height, detail, color, False, "center", 8.6)


def arrow(ax, x, y, x1, y1):
    ax.add_patch(FancyArrowPatch((x, y), (x1, y1), color=GRAY, arrowstyle="-|>", mutation_scale=10, lw=1.1))


def flow():
    fig, ax = canvas(1.86)
    note(ax, .006, .935, "PANCAKE     /     SOURCE TICKS", GRAY, True, size=8.2)
    tile(ax, .008, .525, .265, .31, FAINT, "Entry and decoding", "5,502,930,250", BLUE)
    tile(ax, .314, .525, .335, .31, MINT, "Request hash tree", "22,318,162,261,191,366,671,830", TEAL)
    tile(ax, .69, .525, .30, .31, SAND, "Validation", "9 + fixed fee + visits", RUST)
    for x in (.277, .651):
        note(ax, x+.018, .675, "+", GRAY, True, "center", 13)
    tile(ax, .008, .06, .425, .295, INK, "Apply the compiler theorem", "5,072,256 × source budget + 5,186,101", "white")
    arrow(ax, .224, .515, .224, .358)
    arrow(ax, .44, .204, .51, .204)
    tile(ax, .52, .06, .47, .295, FAINT, "RISC-V steps", "Bound for a matching halt on this input", BLUE)
    save(fig, "flow")


def coverage():
    values = {row["module"]: int(row["validation_720"]) for row in table("coverage")}
    labels = [("Scan", "Basic cost rules"), ("Calibrate", "Local constants"), ("RlpScan", "RLP decoding"),
              ("HashScan", "Hash tables"), ("FeeScan", "Header arithmetic"), ("EncodeScan", "Access lists and encoding"),
              ("MergeScan", "Sorting and restoration"), ("PrimeScan", "Trie walks and P-256"),
              ("InverseScan", "Binary inversions"), ("InsertScan", "Trie insertion")]
    fig, ax = canvas(2.87)
    note(ax, .005, .954, "CUMULATIVE PROOF STAGE", GRAY, True, size=8)
    note(ax, .389, .954, "PRICED ROUTINES", TEAL, True, size=8)
    note(ax, .993, .954, "OPEN", RUST, True, "right", 8)
    for i, (k, title) in enumerate(labels):
        y = .856 - i*.09
        n = values[k]
        note(ax, .006, y, title, bold=i in (0, 9), size=8.55)
        start, span = .389, .503
        ax.barh([y], [span], left=start, color=SAND, height=.063)
        ax.barh([y], [span*n/720], left=start, color=TEAL if i in (0, 9) else "#478883", height=.063)
        note(ax, start + span*n/720 - .012, y, str(n), "white", True, "right", 8.3)
        note(ax, .99, y, str(720-n), RUST, True, "right", 8.55)
    save(fig, "coverage")


def layers(data):
    fig, ax = canvas(2.02)
    scenario = data["policies"]["LayerBound"]
    margin = data["source_limit"] - data["layered_fixed"]
    labels = ["EVM frame loop", "Transaction loop", "11 heavier helpers", "Other helpers"]
    charges = data["charges"]
    colors = [INK, BLUE, TEAL, RUST]
    for x, t in zip([.005, .308, .526, .635], ["CLASS", "TICKS / ENTRY", "CAP", "SHARE OF AVAILABLE TICKS"]):
        note(ax, x, .94, t, GRAY, True, size=7.8)
    for i, (label, w, n, ticks, color) in enumerate(zip(labels, charges, scenario["cap_bits"], scenario["contributions"], colors)):
        y = .775 - i*.163
        share = ticks/margin
        note(ax, .005, y, label, color, True, size=8.8)
        note(ax, .473, y, f"{w:,}", INK, False, "right")
        note(ax, .54, y, "$2^{"+str(n)+"}$", INK, False, "center", 10)
        ax.barh([y], [.236], left=.637, height=.080, color=FAINT)
        ax.barh([y], [.236*share/.5], left=.637, height=.080, color=color)
        note(ax, .993, y, f"{share:.2%}", color, True, "right", 8.6)
    note(ax, .005, .075, "Total reserved", bold=True, size=8.7)
    start = .307
    ax.barh([.075], [.567], left=start, height=.083, color=FAINT)
    for color, ticks in zip(colors, scenario["contributions"]):
        width = .567*ticks/margin
        ax.barh([.075], [width], left=start, height=.083, color=color)
        start += width
    note(ax, .993, .075, f"{sum(scenario['contributions'])/margin:.2%}", INK, True, "right", 8.6)
    save(fig, "layers")


def empirical():
    hot = list(csv.DictReader((STEPS / "results/hot_functions.csv").open()))
    fig, ax = canvas(1.84)
    total = trace("overall_accepted")
    leaders = hot[:2]
    values = [int(x["own"]) for x in leaders]
    values.append(total - sum(values))
    labels = [x["function"] for x in leaders] + ["All other work"]
    colors = [INK, TEAL, BLUE]
    note(ax, .005, .95, "ACCEPTED TRACE     /     EXCLUSIVE RISC-V STEPS", GRAY, True, size=8)
    start = .005
    for v, color in zip(values, colors):
        width = .99*v/total
        ax.barh([.755], [width], left=start, height=.177, color=color)
        start += width
    for i, (label, v, color) in enumerate(zip(labels, values, colors)):
        y = .51 - i*.191
        ax.barh([y], [.026], left=.005, height=.090, color=color)
        note(ax, .055, y, label, color, True)
        note(ax, .723, y, f"{v:,}", align="right")
        note(ax, .993, y, f"{v/total:.2%}", color, True, "right")
    save(fig, "trace")


def trie():
    fig, ax = canvas(2.05)
    note(ax, .008, .949, "ONE CONTINUING INSERTION TURN", GRAY, True, size=8.25)
    tile(ax, .009, .562, .267, .278, FAINT, "Parent slot v", "holds node w", BLUE)
    tile(ax, .368, .562, .268, .278, SAND, "Invalidate w", "clear cache words", RUST)
    tile(ax, .727, .562, .265, .278, MINT, "Read child at a", "observe b", TEAL)
    arrow(ax, .279, .701, .366, .701)
    arrow(ax, .643, .701, .725, .701)
    arrow(ax, .86, .546, .86, .409)
    tile(ax, .635, .098, .357, .29, FAINT, "Write w back to v", "restore the original value", BLUE)
    tile(ax, .009, .098, .517, .29, MINT, "Continue with slot a and node b", "If a = v and b is nonzero, b must equal w.", TEAL)
    arrow(ax, .63, .24, .529, .24)
    save(fig, "trie")


def scale(data):
    fig = plt.figure(figsize=(6.55, 2.26))
    ax = fig.add_axes((.335, .24, .624, .72))
    fixed = 5072256*data["layered_fixed"]+5186101
    values = [trace("overall_rejected"), fixed, data["policies"]["Routes"]["conditional_K"],
              data["policies"]["LayerBound"]["conditional_K"], data["lean_K"]]
    colors = [BLUE, GRAY, TEAL, TEAL, INK]
    labels = ["Observed rejection", "Fixed term alone", "Smaller caps (if proved)",
              "Four caps (if proved)", "Lean reference"]
    ax.set_xlim(11, 38)
    ax.set_ylim(-.52, 4.52)
    ax.set_xticks([12, 16, 20, 24, 28, 32, 36], ["$10^{"+str(i)+"}$" for i in range(12, 37, 4)])
    ax.set_yticks(range(5), labels[::-1], fontsize=8.6)
    ax.grid(axis="x")
    for y, v, color in zip(range(4, -1, -1), values, colors):
        x = math.log10(v)
        ax.hlines(y, 11, x, color=LINE, linewidth=1.7)
        ax.scatter(x, y, s=35, zorder=4, color=color)
        sign = -1 if x > 32 else 1
        val = f"{v:.2e}".split("e+")
        ax.text(x+sign*.8, y, "$"+val[0]+r"\times 10^{"+val[1]+"}$", color=color, va="center",
                ha="right" if sign == -1 else "left", fontsize=8.6, bbox=dict(facecolor="white", alpha=.92, pad=.45, linewidth=0))
    ax.set_xlabel("RISC-V steps on a logarithmic scale", fontsize=8.4)
    save(fig, "scale")


if __name__ == "__main__":
    data = json.loads((DATA / "results.json").read_text())
    flow()
    coverage()
    layers(data)
    empirical()
    trie()
    scale(data)
