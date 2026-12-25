#!/usr/bin/env python3
"""Generate Figure 1: Discovery & Proof Architecture schematic (7.80in x 3.85in, 300 DPI).

Theorem labels follow the rendered Draft 3 numbering (one shared counter in
hughes-article.cls): Thms. 1-4, Cor. 5, Prop. 6, Conj. 7."""
from __future__ import annotations

import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from PIL import Image

OUT_DIR = pathlib.Path(__file__).resolve().parent
OUT_PNG = OUT_DIR / "discovery_architecture.png"
OUT_LOG = OUT_DIR / "discovery_architecture.out"

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
SLATE = "#4A5568"
INK = "#1A1A1A"


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_col=INK):
    box = mpatches.FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.008,rounding_size=0.012",
        facecolor=fc, edgecolor=ec, linewidth=1.1, zorder=2,
    )
    ax.add_patch(box)
    ax.text(
        x + 0.012, y + h - 0.022, title,
        ha="left", va="top", fontsize=8.0, fontweight="bold", color=title_col, zorder=3,
    )
    ax.text(
        x + 0.012, y + h - 0.072, body,
        ha="left", va="top", fontsize=7.2, color=INK, linespacing=1.34, zorder=3,
    )


def draw_arrow(ax, x0, y0, x1, y1, col=SLATE):
    ax.annotate(
        "", xy=(x1, y1), xytext=(x0, y0),
        arrowprops=dict(arrowstyle="-|>,head_length=0.55,head_width=0.30", color=col, lw=1.2),
        zorder=4,
    )


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "text.color": INK,
    })

    fig, ax = plt.subplots(figsize=(7.80, 3.85), dpi=300, facecolor="white")
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    col_w = 0.295
    xs = [0.012, 0.352, 0.692]
    headers = ["1. What Was Found", "2. How It Was Found", "3. How Each Part Was Verified"]
    for x, txt in zip(xs, headers):
        hdr = mpatches.Rectangle((x, 0.91), col_w, 0.070, facecolor=NAVY, edgecolor="none", zorder=2)
        ax.add_patch(hdr)
        ax.text(x + col_w / 2, 0.945, txt, ha="center", va="center",
                fontsize=8.5, fontweight="bold", color="white", zorder=3)

    # Row 1: y in [0.64, 0.88] (h = 0.24)
    draw_box(
        ax, xs[0], 0.64, col_w, 0.24,
        "Exact Thresholds (Thms. 1 & 2)",
        "• t_walk(2,4) = t_path(2,4) = 8\n"
        "• t_walk(3,3) = t_path(3,3) = 9\n"
        "Settles Girão et al. Conjs. 1.7 &\n"
        "5.3 for (2,4) & (3,3) after (2,3)",
        TINT, NAVY, NAVY,
    )
    draw_box(
        ax, xs[1], 0.64, col_w, 0.24,
        "Kernel Heredity & Obstructions",
        "Bit-packed CodeTrie + extension\n"
        "certificates checked by rfl:\n"
        "• (2,4) through n=9 (Bad24, Ext24)\n"
        "• (3,3) through n=10 (Bad33, Ext33)",
        GREEN_BG, GREEN, GREEN,
    )
    draw_box(
        ax, xs[2], 0.64, col_w, 0.24,
        "Pure Lean 4 Kernel (Thms. 1–2)",
        "Unconditional in Lean 4 kernel\n"
        "(0 sorry, 0 native_decide, 0 SAT\n"
        "hypotheses); earlier external SAT\n"
        "cross-checks agree (not relied on)",
        GREEN_BG, GREEN, GREEN,
    )

    # Row 2: y in [0.37, 0.61] (h = 0.24)
    draw_box(
        ax, xs[0], 0.37, col_w, 0.24,
        "Grid Structure (Thms. 3–4, Cor. 5)",
        "• Lower bound t(ℓ,k) ≥ ℓ^(k−1)\n"
        "• d-colouring avoiding ℓ-flashes\n"
        "  ↔ grid embedding in [ℓ]^d\n"
        "• Colour Reduction ⇒ Conj. 1.7",
        TINT, NAVY, NAVY,
    )
    draw_box(
        ax, xs[1], 0.37, col_w, 0.24,
        "Constructive Proofs",
        "• Lexicographic grid [ℓ]^(k−1)\n"
        "• Height map h_c(v) = max colour-c\n"
        "  incoming walk length\n"
        "• Rédei & Stearns TT₄ lemmas",
        GREEN_BG, GREEN, GREEN,
    )
    draw_box(
        ax, xs[2], 0.37, col_w, 0.24,
        "Lean 4 Kernel (Thms. 3–4, Cor. 5)",
        "1,644 audited declarations in the\n"
        "closure (Mathlib, 3 standard axioms):\n"
        "grid lower bound, height-map\n"
        "equivalence, t(ℓ,2)=ℓ, t(2,3)=4",
        GREEN_BG, GREEN, GREEN,
    )

    # Row 3: y in [0.13, 0.34] (h = 0.21)
    draw_box(
        ax, xs[0], 0.13, col_w, 0.21,
        "Extremal Census (Prop. 6)",
        "Walk-good = grid-embeddable for\n"
        "(2,3), (2,4), (3,3) at every size n:\n"
        "43 extremal (2,4) & 107 (3,3) classes",
        TINT, NAVY, NAVY,
    )
    draw_box(
        ax, xs[1], 0.13, col_w, 0.21,
        "WL-3 Non-Iso & Grid Certificates",
        "Pure-kernel grid embeddings +\n"
        "3-round Weisfeiler–Leman sorting\n"
        "& backtracking non-isomorphism",
        GREEN_BG, GREEN, GREEN,
    )
    draw_box(
        ax, xs[2], 0.13, col_w, 0.21,
        "Pure Lean 4 Kernel (Prop. 6)",
        "prop_grid_classification_unconditional\n"
        "proves all 3 class sequences &\n"
        "43 / 107 extremal grid counts in kernel",
        GREEN_BG, GREEN, GREEN,
    )

    # Clean horizontal arrows between aligned rows
    for y_mid, col in ((0.76, GREEN), (0.49, GREEN), (0.235, GREEN)):
        draw_arrow(ax, xs[0] + col_w + 0.004, y_mid, xs[1] - 0.004, y_mid, col)
        draw_arrow(ax, xs[1] + col_w + 0.004, y_mid, xs[2] - 0.004, y_mid, col)

    # Flat borderless footer bar for Unsettled frontier (zero clickable pill styling)
    foot = mpatches.Rectangle((0.012, 0.015), 0.975, 0.088, facecolor=PANEL, edgecolor="none", zorder=2)
    ax.add_patch(foot)
    ax.text(0.024, 0.059, "Unsettled", ha="left", va="center",
            fontsize=8.0, fontweight="bold", color=SLATE, zorder=3)
    ax.text(
        0.125, 0.059,
        "Colour Reduction (Conj. 7): proved for (2,3), (2,4), (3,3); no counterexample for n ≤ 8 at (4,3), (2,5). "
        "t(4,3) ∈ [16, 128]; t(2,5) ∈ [16, 1312].",
        ha="left", va="center", fontsize=6.8, color=INK, zorder=3,
    )

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    with Image.open(OUT_PNG) as im:
        w_px, h_px = im.size
    OUT_LOG.write_text(
        f"wrote {OUT_PNG.name}: {w_px}x{h_px} px (AR={w_px/h_px:.3f}, 300 DPI)\n",
        encoding="utf-8",
    )
    print(OUT_LOG.read_text(encoding="utf-8").strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
