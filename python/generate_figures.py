#!/usr/bin/env python3
"""
Deterministic publication-grade vector PDF figure generator for Paper #4.
Generates:
  - paper/figures/fig1_propA_pareto_tradeoff.pdf
  - paper/figures/fig2_fold_crlb_and_hfree.pdf
  - paper/figures/fig3_cyclic_and_e1_circle.pdf
"""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 8.5,
            "axes.labelsize": 8.5,
            "axes.titlesize": 9.0,
            "legend.fontsize": 7.2,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "axes.linewidth": 0.7,
            "lines.linewidth": 1.4,
            "lines.markersize": 4.6,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )


def make_fig1(bench: dict, out_path: Path) -> None:
    e1 = bench["exp1_balanced_k5"]
    us = [1, 2, 3]
    keys = ["u1_L5", "u2_L6", "u3_L7"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.85), dpi=300)

    # Panel (a): Median min pairwise separation gap vs u
    styles = [
        ("full_hub", "Full $(R_6)_{\\mathrm{hub}}$", "#1b6ca8", "o", "-"),
        ("ku_diags", "$k = u$ hub diagonals", "#2a9d8f", "s", "--"),
        ("k1_rand", "$k = 1$ random $\\langle W, R_6\\rangle$", "#e9a02a", "^", "-."),
        ("k1_diag", "$k = 1$ pred. $(R_6)_{11}$", "#c0392b", "D", ":"),
    ]
    for skey, lbl, col, mk, ls in styles:
        vals = [e1[k]["strategies"][skey]["median_min_pairwise_gap"] for k in keys]
        ax1.semilogy(us, vals, color=col, marker=mk, linestyle=ls, label=lbl)

    r2 = (
        e1["u2_L6"]["strategies"]["full_hub"]["median_min_pairwise_gap"]
        / e1["u2_L6"]["strategies"]["k1_diag"]["median_min_pairwise_gap"]
    )
    r3 = (
        e1["u3_L7"]["strategies"]["full_hub"]["median_min_pairwise_gap"]
        / e1["u3_L7"]["strategies"]["k1_diag"]["median_min_pairwise_gap"]
    )
    ax1.annotate(
        f"{r2:.1f}$\\times$ gap",
        xy=(2, e1["u2_L6"]["strategies"]["k1_diag"]["median_min_pairwise_gap"]),
        xytext=(2.18, 3.0e-2),
        fontsize=7.3,
        color="#c0392b",
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.7),
    )
    ax1.annotate(
        f"{r3:,.1f}$\\times$ gap",
        xy=(3, e1["u3_L7"]["strategies"]["k1_diag"]["median_min_pairwise_gap"]),
        xytext=(2.20, 3.0e-4),
        fontsize=7.3,
        color="#c0392b",
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.7),
    )
    ax1.set_xticks(us)
    ax1.set_xticklabels(["$u=1$\n(4 roots)", "$u=2$\n(16 roots)", "$u=3$\n(64 roots)"])
    ax1.set_ylabel(r"Median min pairwise gap $\Delta_{\min}$")
    ax1.set_title("(a) 1D-Projection Compression ($K=5$)")
    ax1.set_ylim(1e-4, 2.0)
    ax1.grid(True, which="both", alpha=0.25, lw=0.5)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, handlelength=2.0)

    # Panel (b): Complete k = 1..6 Pareto frontier at (3, 7) (64 exact real roots)
    p3 = e1["u3_L7"]["pareto_k1_to_6"]
    ks = [1, 2, 3, 4, 5, 6]
    p_styles = [
        ("canonical", "Canonical (diags first)", "#1b6ca8", "o", "-"),
        ("random_ortho", "Random orthonormal", "#2a9d8f", "^", "--"),
        ("d_optimal", "Local D-optimal greedy", "#c0392b", "s", ":"),
    ]
    for mkey, lbl, col, mk, ls in p_styles:
        vals = [p3[mkey][str(k)]["median_min_pairwise_gap"] for k in ks]
        ax2.semilogy(ks, vals, color=col, marker=mk, linestyle=ls, label=lbl)

    g1 = p3["canonical"]["1"]["median_min_pairwise_gap"]
    g2 = p3["canonical"]["2"]["median_min_pairwise_gap"]
    ax2.annotate(
        f"{g2 / g1:.1f}$\\times$ jump\n(100% @ $\\sigma{{=}}10^{{-2}}$)",
        xy=(2, g2),
        xytext=(2.55, 4.0e-3),
        fontsize=6.8,
        color="#1b6ca8",
        arrowprops=dict(arrowstyle="->", color="#1b6ca8", lw=0.7),
    )
    ax2.set_xticks(ks)
    ax2.set_xticklabels([f"$k={k}$" for k in ks])
    ax2.set_xlabel(r"Number of scalar $R_6$ hub readouts $k$")
    ax2.set_ylabel(r"Median min pairwise gap $\Delta_{\min}(k)$")
    ax2.set_title("(b) Algebra-vs.-Noise Pareto at $(3, 7)$ (64 roots)")
    ax2.set_ylim(1.5e-4, 1.5)
    ax2.grid(True, which="both", alpha=0.25, lw=0.5)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, handlelength=2.0)

    fig.tight_layout(pad=0.9)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(bench: dict, certs: dict, out_path: Path) -> None:
    e2 = bench["exp2_propC_fold"]
    hf = certs["resultD_hfree"]["hfree_cleared_det_u_invariance"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.85), dpi=300)

    # Panel (a): Unit-path positive fold CRLB vs relative fold distance delta/delta_max (K = 5..8)
    colors = {"K5_L5": "#1b6ca8", "K6_L7": "#2a9d8f", "K7_L9": "#e76f51", "K8_L11": "#6a4c93"}
    labels = {"K5_L5": "$K{=}5$", "K6_L7": "$K{=}6$", "K7_L9": "$K{=}7$", "K8_L11": "$K{=}8$"}
    for key in ("K5_L5", "K6_L7", "K7_L9", "K8_L11"):
        rows = e2[key]
        rds = [r["rel_delta"] for r in rows]
        c_base = [r["crlb_FK_alone"] for r in rows]
        c_aug = [r["crlb_FK_plus_1scalar"] for r in rows]
        ax1.loglog(rds, c_base, color=colors[key], linestyle="--", marker="o", alpha=0.85, label=f"{labels[key]}: $F_K$")
        ax1.loglog(rds, c_aug, color=colors[key], linestyle="-", marker="s", label=f"{labels[key]}: $+1$")

    ax1.set_xlabel(r"Relative fold distance $\delta / \delta_{\max}$")
    ax1.set_ylabel("Linearized Gaussian CRLB")
    ax1.set_title("(a) Fold Stabilization via One Scalar")
    ax1.set_ylim(25, 4.5e7)
    ax1.grid(True, which="both", alpha=0.25, lw=0.5)
    ax1.legend(
        loc="upper right",
        fontsize=5.8,
        ncol=2,
        columnspacing=0.65,
        handletextpad=0.30,
        handlelength=1.45,
        frameon=True,
        framealpha=0.94,
    )

    # Panel (b): Theorem 5 h-free cleared-determinant monomial reduction
    rs = np.arange(len(hf))
    w = 0.34
    mon_orig = [row["orig_monomials"] for row in hf]
    mon_hf = [row["hfree_monomials"] for row in hf]
    ax2.bar(rs - w / 2, mon_orig, width=w, color="#8d99ae", edgecolor="#2b2d42", lw=0.6, label=r"With $h$ ($h\,\det D = 1$)")
    ax2.bar(rs + w / 2, mon_hf, width=w, color="#1b6ca8", edgecolor="#0f3d5e", lw=0.6, label="$h$-free cleared $\\det$")
    ax2.set_yscale("log")
    ax2.set_xticks(rs)
    ax2.set_xticklabels([f"$r={row['r']}$\n({row['hfree_vars']}v, d={row['hfree_aux_deg']})" for row in hf])
    ax2.set_xlim(-0.55, len(hf) - 0.14)
    ax2.set_ylabel("Auxiliary monomial count (log)")
    ax2.set_title("(b) Theorem 5 $h$-Free Monomial Collapse")
    ax2.set_ylim(10, 2.5e10)
    ax2.grid(True, axis="y", which="both", alpha=0.25, lw=0.5)
    nudges = [0.02, 0.04, 0.11]
    for idx, row in enumerate(hf):
        red = row["monomial_reduction_floor_x10"] / 10.0
        lbl_r = f"{red:,.1f}$\\times$"
        ax2.text(
            rs[idx] + w / 2 + nudges[idx],
            mon_hf[idx] * 2.1,
            lbl_r,
            ha="center",
            va="bottom",
            fontsize=6.5,
            fontweight="bold",
            color="#1b6ca8",
        )
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=0.9)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig3(bench: dict, out_path: Path) -> None:
    c716 = bench["exp3_propB_e1"]["u7_L16_circle_e1"]
    e4 = bench["exp4_cyclic_network_krylov"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.85), dpi=300)

    # Panel (a): Closed loop in centered ((R_7)_{11}, (R_7)_{bb}) on the (7, 16) rank-111 positive circle
    xs_raw = c716["circle_loop_r7_00"] + [c716["circle_loop_r7_00"][0]]
    ys_raw = c716["circle_loop_r7_bb"] + [c716["circle_loop_r7_bb"][0]]
    xm = 0.5 * (min(xs_raw) + max(xs_raw))
    ym = 0.5 * (min(ys_raw) + max(ys_raw))
    xs = [v - xm for v in xs_raw]
    ys = [v - ym for v in ys_raw]
    ta = [c716["twin_a_r7_pair"][0] - xm, c716["twin_a_r7_pair"][1] - ym]
    tb = [c716["twin_b_r7_pair"][0] - xm, c716["twin_b_r7_pair"][1] - ym]
    b_idx = c716["k2_diag_index"] + 1  # 1-indexed port label

    ax1.plot(xs, ys, color="#1b6ca8", lw=1.5, label=r"$R_7(\theta)$ loop ($\theta \in [0, 2\pi)$)")
    ax1.axvline(ta[0], color="#c0392b", linestyle="--", lw=1.0, alpha=0.85, label=r"Fixed $k{=}1$ level")
    ax1.scatter([ta[0], tb[0]], [ta[1], tb[1]], color="#c0392b", s=34, zorder=5, label=r"$k{=}1$ twins ($\Delta{=}0$, w.p.)")
    ymid = 0.5 * (ta[1] + tb[1])
    xspan = max(xs) - min(xs)
    yspan = max(ys) - min(ys)
    ax1.annotate(
        "",
        xy=(ta[0] + 0.04 * xspan, max(ta[1], tb[1])),
        xytext=(ta[0] + 0.04 * xspan, min(ta[1], tb[1])),
        arrowprops=dict(arrowstyle="<->", color="#2a9d8f", lw=1.2),
    )
    ax1.text(
        ta[0] + 0.08 * xspan,
        ymid - 0.04 * yspan,
        f"$k{{=}}2$ gap\n$\\Delta = {c716['k2_second_diag_twin_gap']:.2f}$",
        fontsize=7.1,
        color="#2a9d8f",
        va="center",
        fontweight="bold",
    )
    ax1.set_xlim(min(xs) - 0.08 * xspan, max(xs) + 0.14 * xspan)
    ax1.set_ylim(min(ys) - 0.12 * yspan, max(ys) + 0.42 * yspan)
    ax1.set_xlabel(r"Centered first scalar $(R_7)_{11} - \overline{R}_{11}$")
    ax1.set_ylabel(rf"Centered second scalar $(R_7)_{{{b_idx}{b_idx}}} - \overline{{R}}_{{{b_idx}{b_idx}}}$")
    ax1.set_title(r"(a) Topological $e{=}1$ Twin Obstruction on $(7,16)$ $S^1$")
    ax1.grid(True, alpha=0.25, lw=0.5)
    ax1.legend(loc="upper right", fontsize=6.2, frameon=True, framealpha=0.94, handlelength=1.6)

    # Panel (b): Live 6-node non-tridiagonal cyclic chordal network noisy accuracy vs sigma
    sigmas = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1]
    c_styles = [
        ("full_hub", "Full $(R_6)_{\\mathrm{hub}}$ ($k=3$)", "#1b6ca8", "o", "-"),
        ("k2_diags", "$k = 2$ hub diagonals", "#2a9d8f", "s", "--"),
        ("k1_rand", "$k = 1$ random $\\langle W, R_6\\rangle$", "#e9a02a", "^", "-."),
        ("k1_diag", "$k = 1$ pred. $(R_6)_{11}$", "#c0392b", "D", ":"),
    ]
    for skey, lbl, col, mk, ls in c_styles:
        accs = [100.0 * e4["strategies"][skey]["mean_acc_by_sigma"][str(s)] for s in sigmas]
        ax2.semilogx(sigmas, accs, color=col, marker=mk, linestyle=ls, label=lbl)
    ax2.set_xlabel(r"Readout Gaussian noise level $\sigma$")
    ax2.set_ylabel("Exact-fiber branch accuracy (%)")
    ax2.set_title(r"(b) $6$-Node Cyclic Network ($u{=}2, 16$ roots, $6$ chords)")
    ax2.set_ylim(-4, 106)
    ax2.set_xlim(7e-7, 1.4e-1)
    ax2.grid(True, which="both", alpha=0.25, lw=0.5)
    ax2.legend(loc="lower left", fontsize=6.8, frameon=True, framealpha=0.92, handlelength=2.0)

    fig.tight_layout(pad=0.9)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    setup_style()
    root = Path(__file__).resolve().parent.parent
    bench = json.loads((root / "data" / "propA_noise_separation.json").read_text(encoding="utf-8"))
    certs = json.loads((root / "data" / "p3_exact_certs.json").read_text(encoding="utf-8"))
    fdir = root / "paper" / "figures"
    fdir.mkdir(parents=True, exist_ok=True)
    make_fig1(bench, fdir / "fig1_propA_pareto_tradeoff.pdf")
    make_fig2(bench, certs, fdir / "fig2_fold_crlb_and_hfree.pdf")
    make_fig3(bench, fdir / "fig3_cyclic_and_e1_circle.pdf")
    print(f"[generate_figures] Wrote 3 publication vector PDFs to {fdir}")


if __name__ == "__main__":
    main()
