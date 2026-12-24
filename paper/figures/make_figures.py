"""Draws the three figures of the paper. Needs numpy and matplotlib."""
import itertools
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "checks"))
from pretzel_layouts import layout

COLOURS = ["#0B6E99", "#C4621A", "#3C7A3C"]
INK, GREY, ORANGE = "#333333", "#5E6E78", COLOURS[1]
plt.rcParams.update({"font.family": "sans-serif", "font.size": 8, "pdf.fonttype": 42, "axes.titlesize": 9})


def save(fig, name):
    fig.savefig(os.path.join(HERE, name + ".pdf"), bbox_inches="tight", pad_inches=0.02, metadata={"CreationDate": None})
    if name == "trefoil_pours":                         # for the README
        fig.savefig(os.path.join(HERE, name + ".png"), bbox_inches="tight", pad_inches=0.08, dpi=200)
    plt.close(fig)


def rope(ax, curve, colour, width, halo, step):
    """A thread that covers whatever was drawn before it, itself included."""
    n = len(curve)
    for i in range(0, n - 1, step):
        ax.plot(*curve[i:min(i + step + 1, n)].T, color="white", lw=halo, solid_capstyle="butt", zorder=2)
        ax.plot(*curve[max(i - 2, 0):min(i + step + 2, n)].T, color=colour, lw=width, solid_capstyle="butt", zorder=2)


# --- Figure 1: the trefoil in three pours

def trefoil_layout():
    """The first layout with three pours of the usual diagram, as three curves from bottom to top."""
    def point(t):
        return np.c_[np.sin(t) + 2 * np.sin(2 * t), np.cos(t) - 2 * np.cos(2 * t)]

    def height(t):
        return -np.sin(3 * t)

    T = np.linspace(0, 2 * np.pi, 2401)[:-1]
    P, n = point(T), len(T)
    d = np.roll(P, -1, axis=0) - P
    visits = []                                         # (parameter, number of the crossing, does it pass over?)
    count = 0
    for i in range(n):
        j = np.arange(i + 2, n if i else n - 1)
        w = P[j] - P[i]
        det = d[i, 0] * d[j, 1] - d[i, 1] * d[j, 0]
        ti, tj = (w[:, 0] * d[j, 1] - w[:, 1] * d[j, 0]) / det, (w[:, 0] * d[i, 1] - w[:, 1] * d[i, 0]) / det
        for k in np.where((0 < ti) & (ti < 1) & (0 < tj) & (tj < 1))[0]:
            a, b = T[i], T[j[k]]
            visits += [(a, count, height(a) > height(b)), (b, count, height(b) > height(a))]
            count += 1
    visits.sort()
    assert count == 3
    middle = [(visits[i - 1][0] + visits[i][0]) / 2 for i in range(1, 6)]
    middle.insert(0, (visits[-1][0] - 2 * np.pi + visits[0][0]) / 2)
    partner = {i: j for i in range(6) for j in range(6) if i != j and visits[i][1] == visits[j][1]}
    for cuts in itertools.combinations(range(6), 3):
        arcs = [[(cuts[j] + x) % 6 for x in range((cuts[(j + 1) % 3] - cuts[j]) % 6)] for j in range(3)]
        for order in itertools.permutations(range(3)):
            for direction in itertools.product((1, -1), repeat=3):
                time = {v: (order[j], k) for j, arc in enumerate(arcs) for k, v in enumerate(arc[::direction[j]])}
                if all((time[v] > time[partner[v]]) == visits[v][2] for v in range(6)):
                    curves = {}
                    for j in range(3):
                        a, b = middle[cuts[j]], middle[cuts[(j + 1) % 3]]
                        curve = point(np.linspace(a, b if b > a else b + 2 * np.pi, 500))
                        curves[order[j]] = curve[::direction[j]]
                    return [curves[k] for k in range(3)]


def trefoil_pours():
    pours = trefoil_layout()
    fig, axes = plt.subplots(1, 3, figsize=(5.0, 1.95))
    for k, ax in enumerate(axes):
        for i in range(k + 1):
            rope(ax, pours[i], COLOURS[i] if i == k else "#B9B9B9", 3.2, 6.4, 8)
        i = int(0.55 * len(pours[k]))
        ax.annotate("", xy=pours[k][i + 6], xytext=pours[k][i], zorder=9,
                    arrowprops=dict(arrowstyle="-|>", color=COLOURS[k], lw=0, mutation_scale=15, shrinkA=0, shrinkB=0))
        ax.plot(*pours[k][0], "o", ms=5.5, mfc="white", mec=COLOURS[k], mew=1.4, zorder=10)
        ax.plot(*pours[k][-1], "o", ms=5.5, color=COLOURS[k], zorder=10)
        ax.set(xlim=(-3.35, 3.35), ylim=(-3.6, 3.25), aspect="equal", title=f"Pour {k + 1}")
        ax.axis("off")
    fig.subplots_adjust(0, 0, 1, 0.9, 0.02)
    save(fig, "trefoil_pours")


# --- Figure 2: the position of P(3,3,3,2) with two linked blocks

def pretzel_heights():
    fig, ax = plt.subplots(figsize=(5.0, 3.75))
    half, tall = 0.33, 1.75                             # half the width of a column, and its height
    centre, twists, foot = [1, 2.5, 4.0, 5.5], [3, 3, 3, 2], [1.35, 1.35, 4.75, 4.75]
    left, right = [x - half for x in centre], [x + half for x in centre]
    top = [y + tall for y in foot]

    def line(points, colour, z=2.0):
        x, y = np.array(points).T
        ax.plot(x, y, color="white", lw=4.6, zorder=z, solid_capstyle="butt")
        ax.plot(x, y, color=colour, lw=2.1, zorder=z + 0.1, solid_capstyle="round")

    def turn(x1, x2, y, end1, end2, colour, side1, side2, sign=1):
        """A low (sign 1) or a high (sign -1) at height y, and its two sides up to the heights end1 and end2."""
        t = np.linspace(np.pi, 2 * np.pi, 60)
        rx = (x2 - x1) / 2
        ry = min(0.22, rx)
        arc = np.c_[(x1 + x2) / 2 + rx * np.cos(t), y + sign * ry * (1 + np.sin(t))]
        line([[x1, end1], arc[0]], side1)
        line([arc[-1], [x2, end2]], side2)
        line(arc, colour, 2.3)

    def column(i, colour1, colour2):
        """A twisted column; colour1 belongs to the strand that starts at the lower left."""
        s = np.linspace(0, 1, 400)
        swing, y = half * np.cos(np.pi * twists[i] * s), foot[i] + tall * s
        strands = [(np.c_[centre[i] + swing, y], colour2), (np.c_[centre[i] - swing, y], colour1)]
        for curve, colour in strands[::-1]:
            line(curve, colour)
        for k in range(twists[i]):
            curve, colour = strands[k % 2]
            a, b = int(400 * (k + 0.2) / twists[i]), int(400 * (k + 0.8) / twists[i])
            ax.plot(*curve[a:b].T, color="white", lw=5.4, zorder=4, solid_capstyle="butt")
            ax.plot(*curve[max(a - 6, 0):b + 6].T, color=colour, lw=2.1, zorder=4.1)

    ax.axhspan(0.05, 4.0, color="#F1F4F5", zorder=0, lw=0)
    ax.axhspan(4.0, 7.95, color="#FAF5EE", zorder=0, lw=0)
    turn(left[0], right[3], 0.25, foot[0], foot[3], GREY, GREY, GREY)
    turn(right[1], left[2], 0.55, foot[1], foot[2], ORANGE, ORANGE, GREY)
    turn(right[0], left[1], 0.85, foot[0], foot[1], GREY, GREY, GREY)
    turn(right[0], left[1], 3.55, top[0], top[1], ORANGE, GREY, ORANGE, -1)
    turn(right[2], left[3], 4.2, foot[2], foot[3], ORANGE, ORANGE, GREY)
    turn(right[1], left[2], 6.95, top[1], top[2], ORANGE, GREY, ORANGE, -1)
    turn(right[2], left[3], 7.15, top[2], top[3], GREY, GREY, GREY, -1)
    turn(left[0], right[3], 7.65, top[0], top[3], GREY, GREY, GREY, -1)
    for i, colours in enumerate([(GREY, GREY), (GREY, ORANGE), (GREY, ORANGE), (GREY, GREY)]):
        column(i, *colours)
    for y, text, dashes in ((1.2, "thick level", (5, 2)), (4.0, "thin level", (1, 1.6)), (4.6, "thick level", (5, 2))):
        ax.plot([0.25, 6.05], [y, y], color=INK, lw=0.9, ls=(0, dashes), zorder=1)
        ax.text(6.13, y, text, va="center", color=INK)
    ax.text(6.13, 2.75, "Block 1\n3 lows, 1 high\n3 pours", va="center", color=INK)
    ax.text(6.13, 6.2, "Block 2\n1 low, 3 highs\n3 pours", va="center", color=INK)
    ax.annotate("", xy=(0.12, 7.7), xytext=(0.12, 0.3), arrowprops=dict(arrowstyle="-|>", color=INK, lw=0.9))
    ax.text(-0.02, 4, "height", rotation=90, ha="right", va="center")
    ax.set(xlim=(-0.3, 7.75), ylim=(0, 8))
    ax.axis("off")
    fig.subplots_adjust(0, 0, 1, 1)
    save(fig, "pretzel_heights")


# --- Figure 3: P(3,3,3,2) in six pours

def six_pours():
    P, H = layout((3, 3, 3, 2), 1500)
    layer = (H.sum(axis=1) / 2).astype(int)
    n = len(P)
    starts = [i for i in range(n) if layer[i] != layer[i - 1]]
    pours = {}
    for i, j in zip(starts, starts[1:] + starts[:1]):
        curve = P[[(i + k) % n for k in range((j - i) % n + 1)]]
        curve = curve if H[i, 1] > H[i, 0] else curve[::-1]
        s = np.r_[0, np.cumsum(np.linalg.norm(np.diff(curve, axis=0), axis=1))]
        even = np.linspace(0, s[-1], 700)
        pours[layer[i]] = np.c_[np.interp(even, s, curve[:, 0]), np.interp(even, s, curve[:, 1])]
    fig, axes = plt.subplots(1, 2, figsize=(5.0, 2.95))
    for half, ax in enumerate(axes):
        for k in range(3):
            pour = pours[3 * half + k]
            rope(ax, pour, COLOURS[k], 1.8, 3.6, 6)
            ax.plot(*pour[[0, -1]].T, "o", ms=3.8, color=INK, zorder=10)
            ax.plot([], [], color=COLOURS[k], lw=2.4, label=f"pour {3 * half + k + 1}")
        ax.set(aspect="equal", title=["Pours 1, 2, 3", "Pours 4, 5, 6, laid on top"][half])
        ax.axis("off")
        ax.margins(0.05)
        ax.legend(loc="upper center", bbox_to_anchor=(0.5, 0), ncol=3, handlelength=1.1, columnspacing=1.0, frameon=False)
    fig.subplots_adjust(0, 0.1, 1, 0.92, 0.05)
    save(fig, "six_pours")


if __name__ == "__main__":
    trefoil_pours()
    pretzel_heights()
    six_pours()
