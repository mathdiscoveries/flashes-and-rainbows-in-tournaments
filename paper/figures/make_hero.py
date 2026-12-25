#!/usr/bin/env python3
"""Generate wide-banner Page-1 hero figure (1:1 print scale, 6.50in x 1.72in, 300 DPI)."""
from __future__ import annotations

import itertools
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np
from PIL import Image

OUT_DIR = pathlib.Path(__file__).resolve().parent
OUT_PNG = OUT_DIR / "hero_flashes_and_rainbows_in_tournaments.png"
OUT_LOG = OUT_DIR / "hero_flashes_and_rainbows_in_tournaments.out"

NAVY = "#1B4F72"
GOLD = "#D49B1A"
TEAL = "#1E6B45"
SLATE = "#4A5568"
GRID_EDGE = "#CBD5E1"
INK = "#1A1A1A"


def lex_matrix(l_val: int, d_val: int) -> tuple[list[str], np.ndarray]:
    pts = list(itertools.product(range(1, l_val + 1), repeat=d_val))
    n = len(pts)
    mat = np.zeros((n, n), dtype=int)
    for u in range(n):
        for v in range(u + 1, n):
            c = next(i + 1 for i in range(d_val) if pts[v][i] > pts[u][i])
            mat[u, v] = c
    labels = ["".join(str(x) for x in p) for p in pts]
    return labels, mat


def draw_colour_matrix(
    ax,
    labels: list[str],
    mat: np.ndarray,
    title: str,
    palette: dict[int, str],
    legend_items: list[tuple[str, str]],
):
    n = len(labels)
    ax.set_xlim(-0.5, n - 0.5)
    ax.set_ylim(n - 0.5, -0.5)
    ax.set_aspect("equal")
    for r in range(n):
        for c in range(n):
            if r == c:
                face = "#E2E8F0"
            elif c > r:
                face = palette[int(mat[r, c])]
            else:
                face = "#F8FAFC"
            rect = mpatches.Rectangle(
                (c - 0.48, r - 0.48), 0.96, 0.96,
                facecolor=face, edgecolor="white", linewidth=0.6,
            )
            ax.add_patch(rect)
            if c > r:
                val = int(mat[r, c])
                txt_col = "white" if val in (1, 3) else INK
                ax.text(c, r, str(val), ha="center", va="center", fontsize=6.4, fontweight="bold", color=txt_col)
    ax.set_xticks([])
    ax.set_yticks([0, n - 1])
    ax.set_yticklabels([labels[0], labels[-1]], fontsize=7.6, color=INK)
    ax.tick_params(axis="y", length=0, pad=2)
    for sp in ax.spines.values():
        sp.set_visible(False)
    ax.set_title(title, fontsize=8.3, fontweight="bold", color=INK, pad=5)

    # Clean evenly-spaced legend strip directly below matrix
    total_w = float(n)
    step = (total_w + 0.55) / len(legend_items)
    for idx, (col_hex, lbl) in enumerate(legend_items):
        x0 = -0.5 + idx * step
        sw = mpatches.Rectangle((x0, n + 0.10), 0.52, 0.52, facecolor=col_hex, edgecolor="none", clip_on=False)
        ax.add_patch(sw)
        ax.text(x0 + 0.62, n + 0.38, lbl, ha="left", va="center", fontsize=6.6, color=SLATE, clip_on=False)


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": SLATE,
        "text.color": INK,
    })

    fig = plt.figure(figsize=(6.50, 1.74), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 3,
        width_ratios=[1.05, 1.12, 2.05],
        wspace=0.25,
        left=0.048, right=0.985, top=0.83, bottom=0.20,
    )

    ax_a = fig.add_subplot(gs[0, 0])
    labels_24, mat_24 = lex_matrix(2, 3)
    draw_colour_matrix(
        ax_a,
        labels_24,
        mat_24,
        "A.  [2]$^3$:  t(2, 4) = 8",
        {1: NAVY, 2: GOLD, 3: TEAL},
        [(NAVY, "c1:16"), (GOLD, "c2:8"), (TEAL, "c3:4")],
    )

    ax_b = fig.add_subplot(gs[0, 1])
    labels_33, mat_33 = lex_matrix(3, 2)
    draw_colour_matrix(
        ax_b,
        labels_33,
        mat_33,
        "B.  [3]$^2$:  t(3, 3) = 9",
        {1: NAVY, 2: GOLD},
        [(NAVY, "c1:27"), (GOLD, "c2:9")],
    )

    ax_c = fig.add_subplot(gs[0, 2])
    cases = [
        ("(2, 3)", 4, 56.28, True, "prior"),
        ("(2, 4)", 8, 271.76, True, "this work"),
        ("(3, 3)", 9, 90.03, True, "this work"),
        ("(4, 3)", 16, 128.00, False, "unsettled"),
        ("(2, 5)", 16, 1312.20, False, "unsettled"),
    ]
    ys = np.arange(len(cases))[::-1]
    ax_c.set_xscale("log")
    ax_c.set_xlim(2.6, 13500)
    ax_c.set_ylim(-0.65, len(cases) - 0.35)
    ax_c.grid(axis="x", color="#E2E8F0", linewidth=0.6, zorder=0)
    ax_c.set_axisbelow(True)

    for y, (name, low, hi, settled, tag) in zip(ys, cases):
        bar_col = NAVY if tag == "this work" else "#CBD5E1"
        alpha = 0.88 if tag == "this work" else 0.78
        ax_c.hlines(y, low, hi, color=bar_col, linewidth=3.4 if tag == "this work" else 2.4, alpha=alpha, zorder=2)
        ax_c.plot(hi, y, marker="|", markersize=7, markeredgewidth=1.4, color=SLATE, zorder=3)
        if settled:
            dot_col = NAVY if tag == "this work" else SLATE
            ax_c.scatter([low], [y], s=32, color=dot_col, edgecolor="white", linewidth=0.6, zorder=4)
            txt = f"{low} (was ≤ {int(math.floor(hi))})" if tag == "this work" else f"{low} (≤ {int(math.floor(hi))})"
            ax_c.text(
                hi * 1.15, y, txt, va="center", ha="left", fontsize=7.6,
                fontweight="bold" if tag == "this work" else "normal",
                color=NAVY if tag == "this work" else SLATE,
            )
        else:
            ax_c.scatter([low], [y], s=30, facecolor="white", edgecolor=GOLD, linewidth=1.4, zorder=4)
            ax_c.text(hi * 1.15, y, f"[{low}, {int(math.floor(hi))}]", va="center", ha="left", fontsize=7.5, color=SLATE)

    ax_c.set_yticks(ys)
    ax_c.set_yticklabels([c[0] for c in cases], fontsize=8.0, fontweight="bold", color=INK)
    ax_c.set_xticks([4, 10, 30, 100, 300, 1000])
    ax_c.set_xticklabels(["4", "10", "30", "100", "300", "1000"], fontsize=7.8, color=SLATE)
    ax_c.set_xlabel("t(ℓ, k) vs. Thm. 1.8 bound (log scale)", fontsize=7.8, color=SLATE, labelpad=2)
    ax_c.set_title("C.  Settled Values vs. Prior Bounds", fontsize=8.3, fontweight="bold", color=INK, pad=5)
    ax_c.spines["top"].set_visible(False)
    ax_c.spines["right"].set_visible(False)
    ax_c.spines["left"].set_color(GRID_EDGE)
    ax_c.spines["bottom"].set_color(GRID_EDGE)
    ax_c.tick_params(axis="y", length=0, pad=3)

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    with Image.open(OUT_PNG) as im:
        w_px, h_px = im.size
    OUT_LOG.write_text(
        f"wrote {OUT_PNG.name}: {w_px}x{h_px} px (AR={w_px/h_px:.3f}, 300 DPI)\n"
        f"panel A: [2]^3 (n=8, arcs=28, c1=16, c2=8, c3=4)\n"
        f"panel B: [3]^2 (n=9, arcs=36, c1=27, c2=9)\n"
        f"panel C: (2,3)=4<=56, (2,4)=8<=271, (3,3)=9<=90, (4,3) in [16,128], (2,5) in [16,1312]\n",
        encoding="utf-8",
    )
    print(OUT_LOG.read_text(encoding="utf-8").strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
