"""Generate publication figures for the 1D Kronig-Penney signed finite-cluster inertia paper and intro."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

PAPER_DIR = Path(__file__).resolve().parent.parent
FIG_DIR = PAPER_DIR / "figures"
INTRO_FIG_DIR = PAPER_DIR / "intro" / "figures"


def solve_k_high(alpha, m):
    sgn = (-1) ** m
    lo = m * np.pi + 1e-12
    hi = (m + 1) * np.pi - 1e-12
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        th = 0.5 * (mid - m * np.pi)
        val = 2.0 * mid * np.sin(th) - alpha * np.cos(th)
        if val < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def A_matrix(k, alpha, m, sites, betas):
    sgn = (-1) ** m
    delta = 2.0 * np.cos(k) + alpha * np.sin(k) / k
    h = np.arccosh(0.5 * sgn * delta)
    K = len(sites)
    scale = 2.0 * k * np.sinh(h) / abs(np.sin(k))
    A = np.diag(np.array(betas, dtype=float))
    A[0, 0] += scale
    for i in range(K - 1):
        d = sites[i + 1] - sites[i]
        rho = np.exp(-h * d)
        w = scale / (1.0 - rho * rho)
        A[i, i] += rho * rho * w
        A[i + 1, i + 1] += w
        A[i, i + 1] -= rho * w
        A[i + 1, i] -= rho * w
    return A


def M_matrix(c_m, sites, betas):
    K = len(sites)
    L = np.zeros((K, K))
    for i in range(K - 1):
        g = 1.0 / (sites[i + 1] - sites[i])
        L[i, i] += g
        L[i + 1, i + 1] += g
        L[i, i + 1] -= g
        L[i + 1, i] -= g
    return np.diag(np.array(betas, dtype=float)) + c_m * L


def make_fig1():
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): ordered eigenvalues mu_j(k) in gap m=1 for alpha=3.5, sites=[0,1,4,6], betas=[-3, 2, -4.5, -1]
    alpha = 3.5
    sites = [0, 1, 4, 6]
    betas = [-3.0, 2.0, -4.5, -1.0]
    m = 1
    k_high = solve_k_high(alpha, m)
    c_1 = k_high**2 / alpha + alpha / 4.0

    ks = np.linspace(np.pi + 0.08, k_high - 1e-6, 400)
    evals = np.array([np.linalg.eigvalsh(A_matrix(k, alpha, m, sites, betas)) for k in ks])
    colors = ["#1b7837", "#762a83", "#d95f02", "#2166ac"]
    labels = [r"$\mu_1(k)$", r"$\mu_2(k)$", r"$\mu_3(k)$", r"$\mu_4(k)$"]
    for j in range(4):
        ax1.plot(ks, evals[:, j], color=colors[j], lw=2.0, label=labels[j])

    # Mark exact crossings (mu_1, mu_2) and endpoint eigenvalues lambda_j(M_1)
    M1 = M_matrix(c_1, sites, betas)
    lam1 = np.linalg.eigvalsh(M1)
    for j in range(4):
        ax1.plot(k_high, lam1[j], marker="s", markersize=4.8, color=colors[j], zorder=5)
    root_k = []
    for j in [0, 1]:
        idx = np.where((evals[:-1, j] > 0) & (evals[1:, j] <= 0))[0][0]
        k0 = ks[idx] - evals[idx, j] * (ks[idx + 1] - ks[idx]) / (evals[idx + 1, j] - evals[idx, j])
        root_k.append(k0)
        ax1.plot(k0, 0.0, marker="o", markersize=6.0, markerfacecolor="white",
                 markeredgecolor=colors[j], markeredgewidth=1.8, zorder=7)

    ax1.axhline(0.0, color="black", lw=1.0, ls="--")
    ax1.axvline(k_high, color="#555555", lw=1.0, ls=":")
    ax1.axhspan(-20.0, 0.0, color="#d95f02", alpha=0.08)
    y_top = float(np.max(evals)) * 1.08
    ax1.set_xlim(np.pi, k_high + 0.14)
    ax1.set_ylim(-18.0, y_top)
    ax1.set_xlabel(r"Wavevector $k$ in gap $m=1$")
    ax1.set_ylabel(r"Eigenvalues $\mu_j(k)$ of $R(k)^{-1} + \mathrm{diag}(\beta)$")
    ax1.set_title(r"(a) Strict decrease to $M_1$ ($\alpha=3.5$, $K=4$)")
    ax1.text(k_high + 0.015, 0.35 * y_top, r"$k_{\mathrm{high}}^{(1)}$", fontsize=9, color="#333333")
    ax1.annotate(r"2 gap zeros ($k_1, k_2$)" "\n" r"$\Leftrightarrow \lambda_{1,2}(M_1) < 0$",
                 xy=(root_k[0], 0.0), xytext=(3.18, -14.0), fontsize=8.1,
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9))
    ax1.legend(loc="upper right", frameon=True)
    ax1.grid(True, alpha=0.25)

    # Magnified inset near k_2 and k_high^(1) in open upper-middle whitespace
    ax_in = ax1.inset_axes([0.36, 0.48, 0.40, 0.35])
    mask_in = ks >= 3.92
    for j in [0, 1]:
        ax_in.plot(ks[mask_in], evals[mask_in, j], color=colors[j], lw=1.7)
        ax_in.plot(k_high, lam1[j], marker="s", markersize=4.2, color=colors[j], zorder=5)
    ax_in.plot(root_k[1], 0.0, marker="o", markersize=5.5, markerfacecolor="white",
               markeredgecolor=colors[1], markeredgewidth=1.6, zorder=7)
    ax_in.axhline(0.0, color="black", lw=0.8, ls="--")
    ax_in.axvline(k_high, color="#555555", lw=0.8, ls=":")
    ax_in.set_xlim(3.94, k_high + 0.008)
    ax_in.set_ylim(-1.2, 1.2)
    ax_in.tick_params(labelsize=7)
    ax_in.set_title(r"Near $k_2$ and $k_{\mathrm{high}}^{(1)}$", fontsize=7.5, pad=2)
    ax_in.grid(True, alpha=0.25)

    # Panel (b): eigenvalues lambda_j(M_m) across gaps m = 1, 2, 3, 4 (all 4 branches unclipped)
    ms = [1, 2, 3, 4]
    lam_all = []
    for m_i in ms:
        kh = solve_k_high(alpha, m_i)
        cm = kh**2 / alpha + alpha / 4.0
        lam_all.append(np.linalg.eigvalsh(M_matrix(cm, sites, betas)))
    lam_all = np.array(lam_all)
    for j in range(4):
        ax2.plot(ms, lam_all[:, j], marker="o", lw=1.9, color=colors[j],
                 label=rf"$\lambda_{j+1}(M_m)$")
    ax2.axhline(0.0, color="black", lw=1.0, ls="--")
    ax2.axhspan(-12.0, 0.0, color="#1b7837", alpha=0.08)
    ax2.set_xticks(ms)
    ax2.set_ylim(-12.0, 115.0)
    ax2.set_xlabel(r"Spectral gap index $m$")
    ax2.set_ylabel(r"Eigenvalues $\lambda_j(M_m)$")
    ax2.set_title(r"(b) Monotone climb across gaps ($N_1=2$, $N_{2,3,4}=1$)")
    ax2.annotate(r"$\lambda_1(M_m) < 0$ persists" "\n" r"($\sum \beta_i = -6.5 < 0$)",
                 xy=(3.0, lam_all[2, 0]), xytext=(3.48, 18.0), ha="center", fontsize=8.0,
                 arrowprops=dict(arrowstyle="->", color="#1b7837", lw=0.9))
    ax2.legend(loc="upper left", frameon=True)
    ax2.grid(True, alpha=0.25)

    fig.savefig(FIG_DIR / "fig1_resolvent_monotonicity.pdf")
    plt.close(fig)


def make_fig2():
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.3,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): K=2 phase diagram for alpha=4, d=1 (odd: parity swaps with m) and d=2 (even)
    alpha = 4.0
    ms = np.array([1, 2, 3, 4])
    cms = np.array([solve_k_high(alpha, int(m))**2 / alpha + alpha / 4.0 for m in ms])
    thr_d2 = cms  # 2*c_m/2 = c_m
    thr_d1 = 2.0 * cms

    ax1.fill_between(ms, 0.0, thr_d1, color="#2b83ba", alpha=0.14,
                     label=r"$N_m=1$ ($d=1$, $\sigma_{\mathrm{phys}}^{(1)}=(-1)^m$)")
    ax1.fill_between(ms, thr_d1, 95.0, color="#d7191c", alpha=0.11,
                     label=r"$N_m=2$ ($d=1$, swaps $(-1)^m$)")
    ax1.plot(ms, thr_d1, "o-", color="#2b83ba", lw=2.0, label=r"Threshold $2 c_m / d$ ($d=1$)")
    ax1.plot(ms, thr_d2, "s--", color="#762a83", lw=1.8, label=r"Threshold $2 c_m / d$ ($d=2$)")
    ax1.axhline(0.0, color="black", lw=1.0)
    ax1.set_xticks(ms)
    ax1.set_xlim(1, 4)
    ax1.set_ylim(-5.0, 95.0)
    ax1.set_xlabel(r"Spectral gap index $m$")
    ax1.set_ylabel(r"Attractive depth $-\beta$ ($\alpha=4$)")
    ax1.set_title(r"(a) Two-site inertia regimes and parity swap")
    ax1.text(2.85, 77.0, r"$N_m = 2$ ($d=1$)" "\n" r"odd/even swap", fontsize=8.5, color="#8b0000")
    ax1.text(2.90, 41.0, r"$N_m = 1$ ($d=1$)", fontsize=8.5, color="#1b4f72")
    ax1.legend(loc="upper left", frameon=True)
    ax1.grid(True, alpha=0.25)

    # Panel (b): High-gap survival dichotomy (N_m vs m=1..6) for 3 clusters with slight visual offset
    ms6 = np.array([1, 2, 3, 4, 5, 6])
    n_neg = []
    for m_i in ms6:
        cm = solve_k_high(3.5, int(m_i))**2 / 3.5 + 3.5 / 4.0
        ev = np.linalg.eigvalsh(M_matrix(cm, [0, 1, 4, 6], [-3.0, 2.0, -4.5, -1.0]))
        n_neg.append(int(np.sum(ev < -1e-12)))

    n_zero = []
    for m_i in ms6:
        cm = solve_k_high(3.0, int(m_i))**2 / 3.0 + 3.0 / 4.0
        ev = np.linalg.eigvalsh(M_matrix(cm, [0, 2, 5, 6], [2.0, -3.0, 4.0, -3.0]))
        n_zero.append(int(np.sum(ev < -1e-12)))

    n_pos = []
    for m_i in ms6:
        cm = solve_k_high(2.0, int(m_i))**2 / 2.0 + 2.0 / 4.0
        ev = np.linalg.eigvalsh(M_matrix(cm, [0, 1, 3], [-10.0, 11.0, 1.0]))
        n_pos.append(int(np.sum(ev < -1e-12)))

    ax2.step(ms6, np.array(n_neg, float) + 0.05, where="mid", lw=2.1, color="#1b7837", marker="o",
             label=r"$\sum \beta_i < 0$ ($\alpha=3.5, K=4$, $+0.05$)")
    ax2.step(ms6, np.array(n_zero, float), where="mid", lw=2.1, color="#2166ac", ls="-.", marker="s",
             label=r"$\sum \beta_i = 0$ multipole ($\alpha=3.0, K=4$)")
    ax2.step(ms6, np.array(n_pos, float) - 0.05, where="mid", lw=2.1, color="#d95f02", ls="--", marker="^",
             label=r"$\sum \beta_i > 0$ escape ($\alpha=2.0, K=3$, $-0.05$)")
    ax2.set_xticks(ms6)
    ax2.set_yticks([0, 1, 2])
    ax2.set_ylim(-0.25, 2.45)
    ax2.set_xlabel(r"Spectral gap index $m$")
    ax2.set_ylabel(r"Gap eigenvalue count $N_m$")
    ax2.set_title(r"(b) High-gap survival dichotomy across $m=1\ldots 6$")
    ax2.annotate("Escapes to $N_m=0$\nat $m=4$", xy=(4.0, -0.05), xytext=(4.25, 0.55),
                 fontsize=8.5, arrowprops=dict(arrowstyle="->", color="#d95f02", lw=0.9))
    ax2.legend(loc="upper right", frameon=True)
    ax2.grid(True, alpha=0.25)

    fig.savefig(FIG_DIR / "fig2_k2_parity_and_dichotomy.pdf")
    plt.close(fig)


def make_intro_fig():
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.3,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): Kronig-Penney discriminant Delta(k) = 2*cos(k) + alpha*sin(k)/k for alpha=3.5
    alpha = 3.5
    ks = np.linspace(0.95, 3.0 * np.pi, 1000)
    delta = 2.0 * np.cos(ks) + alpha * np.sin(ks) / ks
    ax1.axhspan(-2.0, 2.0, color="#2b83ba", alpha=0.14, label=r"Bloch bands" "\n" r"($|\Delta(k)| \leq 2$)")
    ax1.axhline(2.0, color="#2b83ba", lw=0.9, ls="--")
    ax1.axhline(-2.0, color="#2b83ba", lw=0.9, ls="--")
    ax1.plot(ks, delta, color="#222222", lw=1.8, label=r"$\Delta(k) = 2\cos k$" "\n" r"$+\, \alpha\sin k / k$")

    # Shade gaps m=1, m=2 and mark roots from verify.py for [0,1,4,6], [-3,2,-4.5,-1]
    k1h = solve_k_high(alpha, 1)
    k2h = solve_k_high(alpha, 2)
    ax1.axvspan(np.pi, k1h, color="#d95f02", alpha=0.14, label=r"Open gaps" "\n" r"($m=1, 2$)")
    ax1.axvspan(2 * np.pi, k2h, color="#d95f02", alpha=0.14)
    for k_star in [3.802880402, 3.965459641, 6.729731444]:
        d_star = 2.0 * np.cos(k_star) + alpha * np.sin(k_star) / k_star
        ax1.plot(k_star, d_star, marker="o", markersize=6.0, color="#b2182b", markeredgecolor="black", zorder=5)
    ax1.annotate(r"Gap $m=1$: 2 states", xy=(3.88, -2.18), xytext=(1.05, -3.35),
                 fontsize=8.2, arrowprops=dict(arrowstyle="->", color="#b2182b", lw=0.9))
    ax1.annotate(r"Gap $m=2$: 1 state", xy=(6.73, 1.98), xytext=(4.12, -3.15),
                 fontsize=8.2, arrowprops=dict(arrowstyle="->", color="#b2182b", lw=0.9))
    ax1.set_xlim(0.95, 3.0 * np.pi)
    ax1.set_ylim(-3.9, 5.1)
    ax1.set_xlabel(r"Wavevector $k$")
    ax1.set_ylabel(r"Bloch discriminant $\Delta(k)$")
    ax1.set_title(r"(a) Spectral gaps and defect modes ($\alpha=3.5$)")
    ax1.legend(loc="upper right", frameon=True, fontsize=7.6, handlelength=1.3,
               handletextpad=0.45, borderpad=0.35, labelspacing=0.4)
    ax1.grid(True, alpha=0.22)

    # Panel (b): Lowest eigenvalue lambda_1(M_m) of dipole vs positive-sum cluster across m=1..6
    ms = np.array([1, 2, 3, 4, 5, 6])
    lam1_dipole = []
    for m_i in ms:
        cm = solve_k_high(4.0, int(m_i))**2 / 4.0 + 1.0
        ev = np.linalg.eigvalsh(M_matrix(cm, [0, 1], [-2.0, 2.0]))
        lam1_dipole.append(ev[0])
    lam1_pos = []
    for m_i in ms:
        cm = solve_k_high(4.0, int(m_i))**2 / 4.0 + 1.0
        ev = np.linalg.eigvalsh(M_matrix(cm, [0, 1], [-3.5, 4.5]))
        lam1_pos.append(ev[0])

    ax2.plot(ms, lam1_dipole, "o-", lw=2.0, color="#2166ac",
             label=r"Zero-sum dipole $(-2.0, +2.0)$ ($\alpha=4$)")
    ax2.plot(ms, lam1_pos, "s--", lw=2.0, color="#d95f02",
             label=r"Positive-sum $(-3.5, +4.5)$ ($\alpha=4$)")
    ax2.axhline(0.0, color="black", lw=1.0, ls=":")
    ax2.axhspan(-1.2, 0.0, color="#2166ac", alpha=0.09)
    ax2.set_xticks(ms)
    ax2.set_ylim(-1.2, 0.9)
    ax2.set_xlabel(r"Spectral gap index $m$")
    ax2.set_ylabel(r"Lowest eigenvalue $\lambda_1(M_m)$")
    ax2.set_title(r"(b) Dipole trapping vs. positive-sum escape")
    ax2.annotate(r"Dipole stays $< 0$" "\n" r"in every gap", xy=(5.0, lam1_dipole[4]),
                 xytext=(3.2, -0.82), fontsize=8.5,
                 arrowprops=dict(arrowstyle="->", color="#2166ac", lw=0.9))
    ax2.annotate(r"Crosses $0$ between" "\n" r"$m=2$ and $m=3$", xy=(2.55, 0.0),
                 xytext=(1.15, 0.45), fontsize=8.5,
                 arrowprops=dict(arrowstyle="->", color="#d95f02", lw=0.9))
    ax2.legend(loc="lower right", frameon=True)
    ax2.grid(True, alpha=0.25)

    fig.savefig(INTRO_FIG_DIR / "fig1_gap_trapping.pdf")
    plt.close(fig)


if __name__ == "__main__":
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_intro_fig()
    print("Generated all 3 PDF figures cleanly.")
