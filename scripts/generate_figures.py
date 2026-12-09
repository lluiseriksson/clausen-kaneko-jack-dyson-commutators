#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for:
  "The Four-Parameter Clausen-Kaneko-Jack Quadratic Transformation,
   Universal All-Beta Jacobi-Selberg Commutator Factorization, Stieltjes-Jacobi
   Crystallization, and All-Dimension Polya-Schur Real-Rootedness of Dyson Kernels"

All polynomial coefficients are imported directly from exact-Q verify_zero_float.py
(zero hardcoded approximate values). Float conversion happens ONLY at the plotting
boundary (numpy.roots / matplotlib rendering).
"""

import sys
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "python"))
import verify_zero_float as vzf  # noqa: E402

FIG_DIR = REPO_ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.2,
    "axes.labelsize": 10.5,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "legend.fontsize": 8.8,
    "axes.linewidth": 0.9,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def exact_poly_roots_sorted(coeffs_asc) -> np.ndarray:
    """Return sorted real parts of roots of exact-Q polynomial (ascending powers)."""
    c_desc = [float(c) for c in reversed(coeffs_asc)]
    roots = np.roots(c_desc)
    return np.sort(np.real(roots))


def exact_poly_eval_complex(coeffs_asc, z: np.ndarray) -> np.ndarray:
    acc = np.zeros_like(z, dtype=np.complex128)
    for c in reversed(coeffs_asc):
        acc = acc * z + float(c)
    return acc


def eval_4F3_unit_circle(m: int, r: int, s: int, theta: Fraction, phi: np.ndarray) -> np.ndarray:
    """Evaluate _4F_3(-r, -(m-r), -s, -(m-s); -m/2, -(m-1)/2, -m-theta; sin^2(phi/2))."""
    q = vzf.Q_4F3_poly(m, r, s, theta)
    # Q(y) = sum_{j=0}^r a_j y^{r-j}, so _4F_3(x) = sum_{j=0}^r a_j * (4x)^j
    x = np.sin(0.5 * phi) ** 2
    val = np.zeros_like(phi, dtype=np.float64)
    for j in range(r + 1):
        aj = float(q[r - j])
        val += aj * ((4.0 * x) ** j)
    return val


def eval_bivariate_G_unit_circle(m: int, s: int, beta: int, phi: np.ndarray) -> np.ndarray:
    """Directly evaluate exact bivariate G(1 - e^{i phi}, 1 - e^{-i phi}) from Beta moments."""
    G = vzf.exact_bivariate_G_r2(m, s, beta)
    w = np.exp(1j * phi)
    z1 = 1.0 - w
    z2 = 1.0 - np.conj(w)
    acc = np.zeros_like(phi, dtype=np.complex128)
    for (i, j), c in G.items():
        acc += float(c) * (z1 ** i) * (z2 ** j)
    return np.real(acc)


# =============================================================================
# Figure 1: Clausen-Kaneko-Jack Unit-Circle Evaluation & Euler-Rolle Ladder
# =============================================================================

def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35), constrained_layout=True)

    # Panel (a): Unit circle evaluation for (m=6, r=2, s=3)
    phi = np.linspace(0.0, np.pi, 300)
    phi_pts = np.linspace(0.12, np.pi - 0.12, 11)
    styles = [
        (r"$\beta = 1\;(\theta=2,\;O(6))$", Fraction(2), "#1b4f72", "-", None),
        (r"$\beta = 2\;(\theta=1,\;U(6))$", Fraction(1), "#117a65", "-", 2),
        (r"$\beta = 4\;(\theta=\frac{1}{2},\;\mathrm{Sp})$", Fraction(1, 2), "#b9770e", "-", 4),
        (r"$\beta = 6\;(\theta=\frac{1}{3})$", Fraction(1, 3), "#7d3c98", "-", 6),
        (r"$\beta = \infty\;(\theta=0,\;\mathrm{Stieltjes})$", Fraction(0), "#c0392b", "--", None),
    ]
    for label, th, color, ls, direct_beta in styles:
        y_4f3 = eval_4F3_unit_circle(6, 2, 3, th, phi)
        ax1.plot(phi / np.pi, y_4f3, color=color, linestyle=ls, lw=1.9, label=label)
        if direct_beta is not None:
            y_G = eval_bivariate_G_unit_circle(6, 3, direct_beta, phi_pts)
            ax1.scatter(phi_pts / np.pi, y_G, color=color, s=26, zorder=5,
                        edgecolors="white", linewidths=0.5)

    ax1.axhline(0.0, color="#555555", lw=0.7, ls=":")
    ax1.set_xlabel(r"Unit-circle angle $\phi / \pi$  ($z_1 = 1 - e^{i\phi},\; z_2 = 1 - e^{-i\phi}$)")
    ax1.set_ylabel(r"${}_2 F_1^{(\beta/2)}(-2,-3;-6-\frac{2}{\beta};\,z_1,z_2)$")
    ax1.set_title(r"(a) Clausen–Kaneko–Jack identity on $(1-z_1)(1-z_2)=1$ ($m=6,r=2,s=3$)")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.14, 1.08)
    ax1.grid(True)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92,
               title=r"Lines: ${}_4 F_3(\sin^2\frac{\phi}{2})$; dots: direct $G$",
               title_fontsize=8.3)

    # Panel (b): Euler-Rolle root contraction ladder for Q_{8,4,4}^{(beta)}(y)
    levels = [
        (r"$\beta=\infty\;(\theta=0)$", Fraction(0), "#c0392b", True),
        (r"$\beta=4\;(\theta=\frac{1}{2},\;\mathrm{Sp})$", Fraction(1, 2), "#b9770e", False),
        (r"$\beta=2\;(\theta=1,\;U(8))$", Fraction(1), "#117a65", False),
        (r"$\beta=1\;(\theta=2,\;O(8))$", Fraction(2), "#1b4f72", False),
        (r"$\beta=\frac{2}{3}\;(\theta=3)$", Fraction(3), "#5b2c6f", False),
    ]
    y_positions = np.arange(len(levels))[::-1]
    all_roots = []
    for idx, (lab, th, col, is_inf) in enumerate(levels):
        Q = vzf.Q_4F3_poly(8, 4, 4, th)
        rts = exact_poly_roots_sorted(Q)
        all_roots.append(rts)
        yp = y_positions[idx]
        ax2.axhline(yp, color="#cccccc", lw=0.8, zorder=1)
        if is_inf:
            # Exact double roots from 70 y^2 - 20 y + 1 = 0
            unique_rts = [rts[0], rts[2]]
            ax2.scatter(unique_rts, [yp, yp], color=col, s=70, zorder=5,
                        edgecolors="black", linewidths=0.9)
            ax2.scatter(unique_rts, [yp, yp], facecolors="none", edgecolors=col,
                        s=185, linewidths=1.3, zorder=4)
            ax2.annotate(r"double roots ($70y^2-20y+1=0$)",
                         xy=(unique_rts[1], yp), xytext=(0.105, yp - 0.34),
                         fontsize=8.2, color=col,
                         arrowprops=dict(arrowstyle="->", color=col, lw=0.85))
        else:
            ax2.scatter(rts, [yp] * len(rts), color=col, s=48, zorder=5,
                        edgecolors="white", linewidths=0.5)

    # Connect root trajectories between consecutive levels
    for k in range(4):
        xs = [all_roots[i][k] for i in range(len(levels))]
        ax2.plot(xs, y_positions, color="#7f8c8d", lw=0.9, ls="--", alpha=0.75, zorder=2)

    ax2.axvline(0.25, color="#999999", lw=0.9, ls=":")
    ax2.text(0.246, 0.08, r"$y = \frac{1}{4}$", ha="right", va="bottom",
             fontsize=8.5, color="#555555")
    ax2.set_yticks(y_positions)
    ax2.set_yticklabels([lv[0] for lv in levels])
    ax2.set_xlabel(r"Zeros $y_k \in (0, \frac{1}{4})$ of $Q_{8,4,4}^{(\beta)}(y)$")
    ax2.set_title(r"(b) Euler–Rolle $\theta \mapsto \theta+1$ root contraction & double-root splitting")
    ax2.set_xlim(0.0, 0.26)
    ax2.set_ylim(-0.55, 4.55)
    ax2.grid(True, axis="x")

    fig.savefig(FIG_DIR / "fig1_clausen_kaneko_and_all_beta_ladder.pdf")
    fig.savefig(FIG_DIR / "fig1_clausen_kaneko_and_all_beta_ladder.png")
    plt.close(fig)


# =============================================================================
# Figure 2: Stieltjes-Jacobi Folding & Continuous Beta Trajectories
# =============================================================================

def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35), constrained_layout=True)

    # Panel (a): Parabolic folding t -> t(1-t) of Jacobi zeros
    t_grid = np.linspace(0.0, 1.0, 300)
    ax1.plot(t_grid, t_grid * (1.0 - t_grid), color="#2c3e50", lw=1.6, alpha=0.55,
             label=r"Folding parabola $y = t(1-t)$")
    ax1.axvline(0.5, color="#aaaaaa", lw=0.8, ls=":")

    cases = [
        (6, 3, 3, r"$(6,3,3)$: $P_3^{(0,0)}$ ($m=2s$, double $y=\frac{1}{10}$)", "#c0392b", "o", 56),
        (6, 2, 3, r"$(6,2,3)$: $P_2^{(1,1)}$ ($m=2s$, double $y=\frac{1}{5}$)", "#8e44ad", "s", 52),
        (5, 2, 3, r"$(5,2,3)$: $P_2^{(1,0)}$ ($r+s=m$, simple!)", "#117a65", "^", 62),
        (7, 3, 3, r"$(7,3,3)$: $P_3^{(0,1)}$ ($m\neq 2s$, simple)", "#1b4f72", "D", 44),
    ]
    for m, r, s, lab, col, mk, sz in cases:
        P_jac = vzf.jacobi_poly_on_01(r, s - r, m - r - s)
        t_roots = exact_poly_roots_sorted(P_jac)
        y_vals = t_roots * (1.0 - t_roots)
        ax1.scatter(t_roots, y_vals, color=col, marker=mk, s=sz, zorder=6,
                    edgecolors="white", linewidths=0.6, label=lab)
        # Draw horizontal pairing chords for symmetric pairs (m == 2*s)
        if m == 2 * s:
            for k in range(r // 2):
                ax1.plot([t_roots[k], t_roots[r - 1 - k]],
                         [y_vals[k], y_vals[r - 1 - k]],
                         color=col, lw=1.2, ls="--", alpha=0.8, zorder=4)

    ax1.set_xlabel(r"Jacobi zero $t_k^* \in (0, 1)$ of $P_r^{(s-r,\, m-r-s)}(1-2t)$")
    ax1.set_ylabel(r"Crystallized zero $y_k^* = t_k^*(1 - t_k^*)$")
    ax1.set_title(r"(a) Stieltjes–Jacobi folding & exact $m=2s$ Gegenbauer double-root locus")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 0.275)
    ax1.grid(True)
    ax1.legend(loc="lower center", frameon=True, framealpha=0.93, fontsize=8.0)

    # Panel (b): Continuous beta trajectories for Q_{6,3,3}^{(beta)}(y)
    betas = np.geomspace(0.25, 120.0, 260)
    traj = np.zeros((len(betas), 3))
    for i, b_val in enumerate(betas):
        # Exact rational theta approximation using integer denominator 10000
        th = Fraction(20000, int(round(b_val * 10000)))
        Q = vzf.Q_4F3_poly(6, 3, 3, th)
        traj[i, :] = exact_poly_roots_sorted(Q)

    cols = ["#1b4f72", "#117a65", "#c0392b"]
    labels = [r"$y_1(\beta) \to \frac{1}{10}^-$",
              r"$y_2(\beta) \to \frac{1}{10}^+$",
              r"$y_3(\beta) \to \frac{1}{4}^-$"]
    for k in range(3):
        ax2.plot(betas, traj[:, k], color=cols[k], lw=2.0, label=labels[k])

    ax2.axhline(0.10, color="#444444", lw=0.9, ls="--")
    ax2.axhline(0.25, color="#444444", lw=0.9, ls="--")
    for b_mark, b_lab in [(1.0, r"$O(6)$"), (2.0, r"$U(6)$"), (4.0, r"$\mathrm{Sp}$")]:
        ax2.axvline(b_mark, color="#888888", lw=0.9, ls=":")
        ax2.text(b_mark * 1.08, 0.008, b_lab, fontsize=8.4, color="#444444", va="bottom")

    ax2.annotate(r"double root $y=\frac{1}{10}$", xy=(42.0, 0.10), xytext=(5.5, 0.145),
                 fontsize=8.5, color="#333333",
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85))
    ax2.set_xscale("log")
    ax2.set_xlabel(r"Dyson parameter $\beta$ (log scale)")
    ax2.set_ylabel(r"Zeros $y_k(\beta)$ of $Q_{6,3,3}^{(\beta)}(y)$")
    ax2.set_title(r"(b) Continuous $\beta$-root flow of $Q_{6,3,3}^{(\beta)}(y)$ to Legendre $P_3$ crystal")
    ax2.set_xlim(0.25, 120.0)
    ax2.set_ylim(0.0, 0.265)
    ax2.grid(True)
    ax2.legend(loc="center right", bbox_to_anchor=(0.985, 0.72), frameon=True, framealpha=0.94)

    fig.savefig(FIG_DIR / "fig2_stieltjes_crystallization_and_jacobi_folding.pdf")
    fig.savefig(FIG_DIR / "fig2_stieltjes_crystallization_and_jacobi_folding.png")
    plt.close(fig)


# =============================================================================
# Figure 3: Quadruple Dyson Kernel Interlacing & Borcea-Branden 2F2 Flow
# =============================================================================

def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35), constrained_layout=True)

    # Panel (a): Quadruple strict interlacing across d = 4, 6, 8, 10, 12
    dims = [4, 6, 8, 10, 12]
    ensembles = [
        (r"$O(d)\;(\theta=2)$", Fraction(2), "#1b4f72", "o", -0.24),
        (r"$U(d)\;(\theta=1)$", Fraction(1), "#117a65", "s", -0.08),
        (r"$\mathrm{Sp}\;(\theta=\frac{1}{2})$", Fraction(1, 2), "#b9770e", "^", +0.08),
        (r"$\beta=\infty\;(\theta=0)$", Fraction(0), "#c0392b", "D", +0.24),
    ]
    for di, d in enumerate(dims):
        ax1.axhline(di, color="#dddddd", lw=0.7, zorder=1)
        # Draw subtle connectors across the 4 ensembles for each root rank k
        rank_rts = []
        for lab, th, col, mk, offset in ensembles:
            p = vzf.dyson_kernel_poly_in_y(d, th)
            rts = exact_poly_roots_sorted(p)
            rank_rts.append((rts, offset))
            ax1.scatter(rts, [di + offset] * len(rts), color=col, marker=mk, s=34,
                        zorder=5, edgecolors="white", linewidths=0.45,
                        label=lab if di == 0 else None)
        m = d // 2
        for k in range(m):
            xs = [rank_rts[e][0][k] for e in range(4)]
            ys = [di + rank_rts[e][1] for e in range(4)]
            ax1.plot(xs, ys, color="#7f8c8d", lw=0.8, alpha=0.65, zorder=3)

    ax1.set_xscale("log")
    ax1.set_yticks(range(len(dims)))
    ax1.set_yticklabels([f"$d = {d}$" for d in dims])
    ax1.set_xlabel(r"Squared kernel zeros $y_k = x_k^2 > 0$ (log scale)")
    ax1.set_title(r"(a) Quadruple strict interlacing $r_d^{(O)} \prec r_d^{(U)} \prec r_d^{(\mathrm{Sp})} \prec r_d^{(\infty)}$")
    ax1.set_ylim(-0.55, len(dims) - 0.45)
    ax1.grid(True, axis="x")
    ax1.legend(loc="lower left", ncol=1, frameon=True, framealpha=0.94, fontsize=8.2)

    # Panel (b): Borcea-Branden symbol _2F_2(-4, 3+theta; 3, 3; y) real root count & loci vs theta
    thetas_pos = np.linspace(0.0, 4.0, 200)
    thetas_neg = np.linspace(-2.5, 0.0, 220)
    thetas_all = np.concatenate([thetas_neg[:-1], thetas_pos])
    real_y = []
    real_th = []
    nonreal_th = []
    for th_val in thetas_all:
        th_q = Fraction(int(round(th_val * 2000)), 2000)
        p = vzf.two_f_two_symbol_poly(4, Fraction(3), th_q)
        c_desc = [float(c) for c in reversed(p)]
        if abs(c_desc[0]) < 1e-12:
            continue
        rts = np.roots(c_desc)
        imag_max = np.max(np.abs(np.imag(rts)))
        if imag_max < 1e-7:
            for r_val in np.sort(np.real(rts)):
                if r_val > 0:
                    real_th.append(th_val)
                    real_y.append(r_val)
        else:
            nonreal_th.append(th_val)
            for r_val in np.real(rts[np.abs(np.imag(rts)) < 1e-7]):
                if r_val > 0:
                    real_th.append(th_val)
                    real_y.append(r_val)

    ax2.axvspan(-2.5, 0.0, color="#fadbd8", alpha=0.45, zorder=0,
                label=r"Unphysical $\theta < 0$ (complex roots)")
    ax2.axvline(0.0, color="#c0392b", lw=1.2, ls="--")
    for th_m, lbl in [(0.5, r"$\mathrm{Sp}$"), (1.0, r"$U$"), (2.0, r"$O$")]:
        ax2.axvline(th_m, color="#888888", lw=0.85, ls=":")
        ax2.text(th_m + 0.06, 20.8, lbl, fontsize=8.4, color="#444444", va="top")

    ax2.scatter(real_th, real_y, s=5.5, color="#1b4f72", alpha=0.85, zorder=4,
                label=r"Real zeros $>0$ of ${}_2 F_2(-4, 3+\theta; 3, 3; y)$")
    if nonreal_th:
        ax2.text(-1.25, 22.5, "Complex\nconjugate\nphase", ha="center", va="center",
                 fontsize=8.6, color="#922b21", fontweight="bold")
    ax2.text(2.55, 15.8, r"All $m=4$ zeros" "\n" r"strictly real $>0$", ha="center", va="center",
             fontsize=8.6, color="#117a65", fontweight="bold")

    ax2.set_xlabel(r"Parameter $\theta = 2/\beta$")
    ax2.set_ylabel(r"Real zero $y > 0$")
    ax2.set_title(r"(b) Borcea–Brändén ${}_2 F_2(-4, 3+\theta; 3, 3; y)$ real-rootedness boundary")
    ax2.set_xlim(-2.5, 4.0)
    ax2.set_ylim(0.0, 29.0)
    ax2.grid(True)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.0)

    fig.savefig(FIG_DIR / "fig3_dyson_kernels_quadruple_interlacing_and_1F2.pdf")
    fig.savefig(FIG_DIR / "fig3_dyson_kernels_quadruple_interlacing_and_1F2.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print(f"Generated 3 figures (PDF + PNG) in {FIG_DIR}")
