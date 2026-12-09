#!/usr/bin/env python3
"""Figures for "All Weighing Matrices of Order at Most 144" and its introduction.

  figures/fig1_frontier_heatmap.png   status of every W(n,k), n = 108..148, n = 0 mod 4
  figures/fig2_solve_times.png        CPU solve times (order 116) and the zero-profile benchmark
  figures/fig_intro_w140_126.png      the explicit W(140,126) as a picture (intro)

Run from anywhere: python3 code/make_figures.py
Reads the witness files in ../../witnesses and the benchmark log results/gsz_bench.txt.
"""
import os, re, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import Patch

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
ROOT = PAPER
sys.path.insert(0, HERE)
import novelty_audit as na               # classical-route catalogue (generous)

OUT = os.path.join(PAPER, "figures")
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({"font.family": "serif", "font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "savefig.dpi": 300})

LIT_CLOSED = {108, 112, 120, 128, 144}   # all k in the literature
ORDERS = list(range(108, 149, 4))
# Order 148: weights with no explicit witness in this project (the generous catalogue
# would credit k = 130, 136 to W(2,2) x W(74,k'), but W(74,65) and W(74,68) are only
# known to pass the necessary sum-of-two-squares test, so they stay open here).
OPEN_148 = {126, 129, 130, 131, 133, 134, 135, 136, 137, 138, 140, 141}


def status(n, k):
    """0 = literature order, 1 = classical route, 2 = new GS witness, 3 = open, -1 = k > n."""
    if k > n:
        return -1
    if n in LIT_CLOSED:
        return 0
    if n == 148 and k in OPEN_148:
        return 3
    if na.routes(n, k):
        return 1
    if k in na.witnesses(n // 4):
        return 2
    return 3


def fig_heatmap():
    K = 149
    Z = np.full((len(ORDERS), K), np.nan)
    counts = {}
    for i, n in enumerate(ORDERS):
        for k in range(K):
            s = status(n, k)
            if s >= 0:
                Z[i, k] = s
                counts[(n, s)] = counts.get((n, s), 0) + 1
    cols = ["#c9c9c9", "#7fa7d1", "#e07b39", "#c0182a"]
    cmap = ListedColormap(cols)
    cmap.set_bad("white")
    fig, ax = plt.subplots(figsize=(7.2, 3.7))
    ax.imshow(np.ma.masked_invalid(Z), aspect="auto", cmap=cmap,
              norm=BoundaryNorm([-0.5, 0.5, 1.5, 2.5, 3.5], 4), interpolation="nearest",
              extent=[-0.5, K - 0.5, len(ORDERS) - 0.5, -0.5])
    ax.set_yticks(range(len(ORDERS)))
    ax.set_yticklabels(ORDERS)
    ax.set_xlabel("weight $k$")
    ax.set_ylabel("order $n$")
    ax.set_xticks(range(0, 149, 12))
    labels = ["order closed in the literature", "classical route (sum, product, family)",
              "new Goethals-Seidel witness", "open ($n = 148$)"]
    ax.legend(handles=[Patch(color=c, label=l) for c, l in zip(cols, labels)],
              loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=2, fontsize=7.5, frameon=False)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig1_frontier_heatmap.png"))
    plt.close(fig)
    return counts


def read_bench(path):
    """CPU benchmark rows (m, zmin, seed, k, found, best, secs); results/gsz_bench.txt."""
    rows = []
    pat = re.compile(r"m=(\d+) zmin=(\d+) seed=(\d+) DONE k=(\d+) .*found=(\d) .*best=(\d+) secs=([\d.]+)")
    for line in open(path):
        mm = pat.search(line)
        if mm:
            m, z, s, k, f, best, t = mm.groups()
            rows.append((int(m), int(z), int(s), int(k), int(f), int(best), float(t)))
    return rows


def read_sa116():
    """Wall-clock solve times of the CPU annealer for the last 17 weights of order 116."""
    out = []
    d = os.path.join(ROOT, "logs", "m6d-sa")
    pat = re.compile(r"DONE k=(\d+) .*found=1 .*secs=([\d.]+)")
    for f in sorted(os.listdir(d)):
        if f.endswith(".txt"):
            for line in open(os.path.join(d, f)):
                mm = pat.search(line)
                if mm:
                    out.append((int(mm.group(1)), float(mm.group(2))))
    return sorted(out)


def fig_solve_times(path):
    sa = read_sa116()
    rows = read_bench(path)
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"width_ratios": [1.25, 1]})
    ax = axes[0]
    ks, ts = zip(*sa)
    ax.bar(range(len(ks)), ts, color="#7fa7d1")
    ax.set_xticks(range(len(ks)))
    ax.set_xticklabels(ks, rotation=90, fontsize=7)
    ax.set_yscale("log")
    ax.set_xlabel("weight $k$ (order 116)")
    ax.set_ylabel("seconds to a witness")
    ax.set_title("(a) CPU annealer, order 116", fontsize=9.5)
    ax = axes[1]
    summary = {}
    cases = [(35, 126, "$W(140,126)$"), (37, 122, "$W(148,122)$")]
    for i, (m, k, lab) in enumerate(cases):
        for j, (filt, c) in enumerate([(False, "#4c6fa0"), (True, "#e07b39")]):
            sel = [r for r in rows if r[0] == m and r[3] == k and ((r[1] > 0) == filt)]
            best = [r[5] for r in sel]
            summary[(m, k, filt)] = (sum(r[4] for r in sel), len(sel), best)
            x = i * 3 + j
            if best:
                ax.scatter(x + np.linspace(-0.25, 0.25, len(best)), best, s=16, color=c, zorder=3,
                           label=("filter on" if filt else "filter off") if i == 0 else None)
    ax.set_xticks([0.5, 3.5])
    ax.set_xticklabels([c[2] for c in cases])
    ax.set_ylim(bottom=-0.5)
    ax.set_ylabel("lowest cost $E$ after 300 s")
    ax.set_title("(b) one CPU core, 300 s per run", fontsize=9.5)
    ax.legend(fontsize=7.5, frameon=False)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig2_solve_times.png"))
    plt.close(fig)
    return sa, summary


def gs_matrix(path):
    v = [int(t) for t in open(path).read().split()]
    m, k = v[0], v[1]
    A, B, C, D = (np.array(v[2 + r * m:2 + (r + 1) * m]) for r in range(4))
    circ = lambda a: np.array([np.roll(a, i) for i in range(m)])
    R = np.fliplr(np.eye(m, dtype=int))
    cA, cB, cC, cD = map(circ, (A, B, C, D))
    BR, CR, DR = cB @ R, cC @ R, cD @ R
    W = np.block([[cA, BR, CR, DR],
                  [-BR, cA, cD.T @ R, -(cC.T @ R)],
                  [-CR, -(cD.T @ R), cA, cB.T @ R],
                  [-DR, cC.T @ R, -(cB.T @ R), cA]])
    assert (W @ W.T == k * np.eye(4 * m, dtype=int)).all(), "not a weighing matrix"
    return W, k


def fig_intro():
    W, k = gs_matrix(os.path.join(ROOT, "witnesses", "gs6e", "GS35_126.txt"))
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.5), gridspec_kw={"width_ratios": [1, 1]})
    cmap = ListedColormap(["#1f3b63", "#ffffff", "#e07b39"])
    axes[0].imshow(W, cmap=cmap, vmin=-1, vmax=1, interpolation="nearest")
    for t in (35, 70, 105):
        axes[0].axhline(t - 0.5, color="#888", lw=0.4)
        axes[0].axvline(t - 0.5, color="#888", lw=0.4)
    axes[0].set_title("$W$: entries $-1$ (blue), $0$ (white), $+1$ (orange)", fontsize=8.5)
    axes[0].set_xticks([]); axes[0].set_yticks([])
    G = W @ W.T
    axes[1].imshow(G, cmap="Greys", interpolation="nearest")
    axes[1].set_title(f"$W W^T$: {k} on the diagonal, 0 elsewhere", fontsize=8.5)
    axes[1].set_xticks([]); axes[1].set_yticks([])
    for a in axes:
        for s in a.spines.values():
            s.set_visible(True)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_intro_w140_126.png"))
    plt.close(fig)


if __name__ == "__main__":
    counts = fig_heatmap()
    for n in ORDERS:
        print(n, {s: counts.get((n, s), 0) for s in range(4)})
    fig_intro()
    bench = os.path.join(PAPER, "results", "gsz_bench.txt")
    if os.path.exists(bench):
        sa, summary = fig_solve_times(bench)
        print("order 116 solve times", sa)
        for key, (solved, tot, best) in sorted(summary.items()):
            print("bench", key, "solved", solved, "of", tot, "lowest defects", sorted(best))
