#!/usr/bin/env python3
"""Figures for the #544 partial result (needs matplotlib).
Certificates are read from checks/witnesses and re-checked by checks/verify.py before plotting."""
import math
import sys
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "checks"))
import verify  # noqa: E402
import matplotlib  # noqa: E402
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "svg.hashsalt": "544", "svg.fonttype": "path"})
INK, MUTED, GRID, REST = "#191919", "#666666", "#e6e6e6", "#d9d9d9"
BLUE, ORANGE = "#2a78d6", "#eb6834"
W = verify.load()
for t, w in W.items():
    assert (len(w["edges"]), verify.check_F(w)) == verify.COUNTS[t]

def save(fig, name):
    for e in ("png", "svg"):
        fig.savefig(HERE / f"{name}.{e}", dpi=200, facecolor="white", metadata={"Date": None} if e == "svg" else None)
    plt.close(fig)

def draw(ax, t):
    w = W[t]; n = w["n"]; p, q = w["p"], w["q"]
    groups = [[p], w["WB"], [q], w["WD"]]
    rest = [v for v in range(n) if all(v not in g for g in groups)]
    k = -(-len(rest) // 4); order = []
    for i, g in enumerate(groups): order += g + rest[i * k:(i + 1) * k]
    assert sorted(order) == list(range(n))
    pos = {v: (math.sin(2 * math.pi * i / n), math.cos(2 * math.pi * i / n)) for i, v in enumerate(order)}
    for a, b in w["edges"]:
        ax.plot(*zip(pos[a], pos[b]), color="#a8a8a8", lw=.9 if n < 30 else .6, zorder=1)
    size = 230 if n < 30 else 130
    for v, (x, y) in pos.items():
        c = INK if v in (p, q) else BLUE if v in w["WB"] else ORANGE if v in w["WD"] else REST
        ax.scatter([x], [y], s=size, color=c, edgecolor="white", lw=1.5, zorder=2)
        name = "p" if v == p else "q" if v == q else str(v)
        ax.text(x, y - .005, name, ha="center", va="center", fontsize=8 if n < 30 else 6,
                color="white" if c in (INK, BLUE) else INK, zorder=3)
    ax.set_title(f"{t} step{'s' * (t > 1)}: gain {n - 4}", fontsize=12, color=INK, pad=14)
    ax.text(0, 1.13, f"{n} vertices, {len(w['edges'])} edges, α = {t + 2}", ha="center", color=MUTED, fontsize=9)
    ax.set(xlim=(-1.15, 1.15), ylim=(-1.12, 1.22), aspect="equal"); ax.axis("off")

def gadgets():
    fig, axes = plt.subplots(2, 3, figsize=(11, 8.2))
    fig.subplots_adjust(left=.02, right=.98, top=.87, bottom=.02, wspace=.05, hspace=.18)
    for ax, t in zip(axes.flat, (1, 2, 3, 4, 6)): draw(ax, t)
    ax = axes.flat[5]; ax.axis("off"); ax.set(xlim=(0, 1), ylim=(0, 1))
    for y, c, s in ((.72, INK, "p, q: deleted when gluing"), (.60, BLUE, "$W_B$: new neighbours of class B"),
                    (.48, ORANGE, "$W_D$: new neighbours of class D"), (.36, REST, "other vertices")):
        ax.scatter([.08], [y], s=150, color=c); ax.text(.16, y, s, va="center", color=INK)
    fig.text(.03, .955, "Certified triangle-free graphs F used in the 4-cycle gluing", fontsize=14, color=INK)
    save(fig, "gadgets")

def gains():
    R = {2: 3, 3: 6, 4: 9, 5: 14, 6: 18, 7: 23}
    steps = [1, 2, 3, 4, 5, 6]
    ours = [verify.GAIN.get(t, verify.G5) for t in steps]
    yang = [R[t + 1] + t for t in steps]                       # composition bound with s=t+1
    martini = [None, 8, 12, 17, 22, 30]                         # EPD 6kuwwg
    prior = [max(y, m or 0) for y, m in zip(yang, martini)]
    assert ours == [4, 8, 13, 18, 22, 30] and prior == [4, 8, 12, 18, 23, 30]
    fig, ax = plt.subplots(figsize=(8.6, 5)); fig.subplots_adjust(left=.09, right=.97, top=.78, bottom=.13)
    for t, o, b in zip(steps, ours, prior):
        ax.plot([t - .13, t + .13], [b - 4 * t, o - 4 * t], color=GRID, lw=2, zorder=1)
        ax.scatter([t - .13], [b - 4 * t], s=95, marker="D", color=ORANGE, edgecolor="white", lw=1.5, zorder=3, label="best earlier guarantee found" if t == 1 else None)
        ax.scatter([t + .13], [o - 4 * t], s=110, color=BLUE, edgecolor="white", lw=1.5, zorder=3, label="this work" if t == 1 else None)
        for x, v in ((t - .13, b), (t + .13, o)):
            ax.annotate(str(v), (x, v - 4 * t), (0, 10), textcoords="offset points", ha="center", color=INK)
    ax.set(xlim=(.5, 6.5), ylim=(-.4, 7), xticks=steps, xlabel="steps $t$", ylabel="guaranteed gain minus $4t$")
    ax.grid(axis="y", color=GRID, lw=.8); ax.set_axisbelow(True); ax.tick_params(length=0, colors=MUTED)
    for s in ("top", "right", "left"): ax.spines[s].set_visible(False)
    ax.legend(loc="upper left", frameon=False)
    fig.text(.03, .93, "Lower bounds for $R(3,k+t)-R(3,k)$, uniform in $k\\geq4$", fontsize=13, color=INK)
    fig.text(.03, .865, "Labels give the gain. Only the three-step bound, 13, exceeds what was found in earlier work.\n"
             "Earlier: Yang (t = 1–5, small k from exact values) and Martini (t = 6).", color=MUTED, fontsize=9, va="center")
    save(fig, "gains")

gadgets(); gains()
print("figures written; plotted certificates re-checked:", sorted(W))
