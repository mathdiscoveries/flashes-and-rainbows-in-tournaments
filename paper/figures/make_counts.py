#!/usr/bin/env python3
"""Generate Figure 2: walk-good (= grid) class counts against OEIS A000568 (Panel A),
and (3, 3) walk-good counts against the Lean-complete path-good list sizes, which
are upper bounds (Panel B)."""
from __future__ import annotations

import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image

OUT_DIR = pathlib.Path(__file__).resolve().parent
OUT_PNG = OUT_DIR / "good_counts.png"
OUT_LOG = OUT_DIR / "good_counts.out"

NAVY = "#1B4F72"
GOLD = "#D49B1A"
TEAL = "#1E6B45"
SLATE = "#4A5568"
GRID = "#E2E8F0"
INK = "#1A1A1A"


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "text.color": INK,
    })

    n_all = np.arange(1, 11)
    a000568 = [1, 1, 2, 4, 12, 56, 456, 6880, 191536, 9733056]
    n_24 = np.arange(1, 9)
    c_24_walk = [1, 1, 2, 4, 11, 43, 75, 43]
    n_33 = np.arange(1, 10)
    c_33_walk = [1, 1, 2, 4, 11, 39, 116, 185, 107]
    c_33_path = [1, 1, 2, 4, 11, 41, 122, 198, 126]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.80, 2.55), dpi=300, facecolor="white")
    plt.subplots_adjust(left=0.095, right=0.985, top=0.87, bottom=0.19, wspace=0.28)

    # Panel A: Log-scale growth vs all tournaments
    ax1.set_yscale("log")
    ax1.plot(n_all, a000568, color="#94A3B8", lw=1.6, marker="s", ms=3.5, ls="--", label="All tournaments (A000568)")
    ax1.plot(n_24, c_24_walk, color=NAVY, lw=2.0, marker="o", ms=4.5, label="(2, 4) walk-good = grid [2]$^3$")
    ax1.plot(n_33, c_33_walk, color=GOLD, lw=2.0, marker="^", ms=4.8, label="(3, 3) walk-good = grid [3]$^2$")

    ax1.annotate("43 → 0\n(n = 9)", xy=(8, 43), xytext=(6.6, 3.6),
                 fontsize=7.3, fontweight="bold", color=NAVY, ha="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax1.annotate("107 → 0\n(n = 10)", xy=(9, 107), xytext=(8.8, 1200),
                 fontsize=7.3, fontweight="bold", color="#8A6208", ha="center",
                 arrowprops=dict(arrowstyle="->", color=GOLD, lw=0.9))

    ax1.set_xlim(0.7, 10.4)
    ax1.set_ylim(0.6, 3.0e7)
    ax1.set_xticks(range(1, 11))
    ax1.set_xlabel("Number of vertices n", fontsize=8.3, color=SLATE)
    ax1.set_ylabel("Isomorphism classes (log scale)", fontsize=8.3, color=SLATE)
    ax1.set_title("A.  Good Classes vs. All Tournaments", fontsize=8.8, fontweight="bold", pad=6)
    ax1.grid(True, which="major", color=GRID, lw=0.6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.tick_params(labelsize=7.8)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor=GRID, fontsize=7.1)

    # Panel B: (3, 3) walk-good classes vs Lean-complete path-good list sizes, n = 5..10
    ns_b = np.arange(5, 11)
    walk_b = [11, 39, 116, 185, 107, 0]
    path_b = [11, 41, 122, 198, 126, 0]
    w = 0.38
    bars_w = ax2.bar(ns_b - w / 2, walk_b, width=w, color=NAVY, label="Walk-good (= grid [3]$^2$)")
    bars_p = ax2.bar(ns_b + w / 2, path_b, width=w, color=GOLD, label="Path-good list size (upper bd.)")

    # Tall walk bars carry their label inside the bar top (white), so the two
    # labels of a pair never collide; short bars keep the label above.
    for rect, val in zip(bars_w, walk_b):
        if val >= 60:
            ax2.text(rect.get_x() + rect.get_width() / 2, val - 6, str(val),
                     ha="center", va="top", fontsize=6.1, color="white", fontweight="bold")
        elif val > 0:
            ax2.text(rect.get_x() + rect.get_width() / 2, val + 4, str(val),
                     ha="center", va="bottom", fontsize=6.6, color=NAVY, fontweight="bold")
    for rect, val in zip(bars_p, path_b):
        if val > 0:
            ax2.text(rect.get_x() + rect.get_width() / 2, val + 4, str(val),
                     ha="center", va="bottom", fontsize=6.6, color="#8A6208", fontweight="bold")
    ax2.text(10.0, 9, "0 / 0", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=TEAL)

    ax2.set_xlim(4.4, 10.6)
    ax2.set_ylim(0, 305)
    ax2.set_xticks(ns_b)
    ax2.set_xlabel("Number of vertices n  [case (3, 3)]", fontsize=8.3, color=SLATE)
    ax2.set_ylabel("Good isomorphism classes", fontsize=8.3, color=SLATE)
    ax2.set_title("B.  (3, 3): Walk Classes vs. Path Bounds", fontsize=8.8, fontweight="bold", pad=6)
    ax2.grid(axis="y", color=GRID, lw=0.6)
    ax2.set_axisbelow(True)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.tick_params(labelsize=7.8)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor=GRID, fontsize=7.1,
               ncol=1, borderaxespad=0.3)

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    with Image.open(OUT_PNG) as im:
        w_px, h_px = im.size
    OUT_LOG.write_text(
        f"wrote {OUT_PNG.name}: {w_px}x{h_px} px (AR={w_px/h_px:.3f}, 300 DPI)\n"
        f"(2,4) walk=grid n=1..8: {c_24_walk} -> 0 at n=9\n"
        f"(3,3) walk=grid n=1..9: {c_33_walk} -> 0 at n=10\n"
        f"(3,3) path n=1..9: {c_33_path} -> 0 at n=10\n",
        encoding="utf-8",
    )
    print(OUT_LOG.read_text(encoding="utf-8").strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
