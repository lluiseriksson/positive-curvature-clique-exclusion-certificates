"""
Generate the 3 publication-grade figures for paper78-positive-curvature-clique-exclusion-certificates
directly from live verify_file outputs and exact rational evaluations.
"""

from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.pos_curv_clique_verifier import verify_file

CERTS_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 240,
})


def fig1_sharp_joins_and_lemma33() -> None:
    """Figure 1: Prop. 6.3 LLY curvature decay on K_{t-1} join E_{n-t+1} & Lemma 3.3 defect bounds."""
    r03 = verify_file(CERTS_DIR / "C03_prop63_sharp_join_t5_n12.json")
    r04 = verify_file(CERTS_DIR / "C04_prop63_sharp_join_t7_n20.json")
    r07 = verify_file(CERTS_DIR / "C07_lemma33_canonical_t5_C32.json")
    r08 = verify_file(CERTS_DIR / "C08_lemma33_scaled_t8_C48.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.55))

    ns = list(range(8, 25))
    k_ss = [n / (n - 1) for n in ns]
    k_si5 = [5 / (n - 1) for n in ns]
    k_si7 = [7 / (n - 1) for n in ns]
    ax1.plot(ns, k_ss, color="#1b5e9c", lw=2.0, label=r"Clique edge $\kappa_{SS} = n/(n-1)$")
    ax1.plot(ns, k_si7, color="#238b45", lw=2.0, label=r"Cross edge $\kappa_{SI} = 7/(n-1)$ ($t=7$)")
    ax1.plot(ns, k_si5, color="#d95f02", lw=2.0, label=r"Cross edge $\kappa_{SI} = 5/(n-1)$ ($t=5$)")
    ax1.scatter([12, 20], [r03["kappa_SI"][0] / r03["kappa_SI"][1], r04["kappa_SI"][0] / r04["kappa_SI"][1]],
                color="#cb181d", s=55, zorder=5, label="Live certified C03, C04")
    ax1.set_title(r"(a) Prop. 6.3 Exact LLY Curvatures on $K_{t-1}\vee \overline{K}_{n-t+1}$")
    ax1.set_xlabel("Order $n$")
    ax1.set_ylabel(r"Exact Lin--Lu--Yau curvature $\kappa(u,v)$")
    ax1.set_ylim(0.1, 1.32)
    ax1.legend(loc="center right", bbox_to_anchor=(0.99, 0.54), frameon=True, framealpha=0.95)
    ax1.grid(alpha=0.25)

    # Panel (b): Lemma 3.3 exact Eq. (1) defect sum vs Lu's 16*t^3*(eps+1/D) bound (< 1)
    cats = ["C07 ($t=5, C=32$)\nExact Eq. (1)", "C07 ($t=5, C=32$)\nLu UB $16t^3(\\varepsilon+\\frac{1}{D})$",
            "C08 ($t=8, C=48$)\nExact Eq. (1)", "C08 ($t=8, C=48$)\nLu UB $16t^3(\\varepsilon+\\frac{1}{D})$"]
    vals = [
        r07["exact_defect"][0] / r07["exact_defect"][1],
        r07["lu_defect_ub"][0] / r07["lu_defect_ub"][1],
        r08["exact_defect"][0] / r08["exact_defect"][1],
        r08["lu_defect_ub"][0] / r08["lu_defect_ub"][1],
    ]
    colors = ["#4292c6", "#08519c", "#74c476", "#238b45"]
    bars = ax2.bar(range(4), vals, color=colors, width=0.55)
    ax2.axhline(1.0, color="#cb181d", lw=1.6, ls="--", label="Rainbow $K_t$ threshold $1$")
    for bar, v in zip(bars, vals):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, v + 0.025, f"{v:.3f}", ha="center", va="bottom", fontsize=7.6)
    ax2.set_xticks(range(4))
    ax2.set_xticklabels(["C07\nExact", "C07\nLu UB", "C08\nExact", "C08\nLu UB"])
    ax2.set_ylim(0.0, 1.18)
    ax2.set_ylabel("Union-bound defect probability")
    ax2.set_title("(b) Lemma 3.3 Rainbow-$K_t$ Defect Chain ($< 1$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax2.grid(axis="y", alpha=0.25)

    assert len(cats) == 4
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_sharp_joins_and_lemma33.png")
    plt.close(fig)


def fig2_prop42_refinement_comparison() -> None:
    """Figure 2: Song (2026) vs Lu (2026) minor-free degree & order scaling and live Prop. 4.2 bounds."""
    r11 = verify_file(CERTS_DIR / "C11_prop42_minor_free_t5_c3.json")
    r12 = verify_file(CERTS_DIR / "C12_prop42_minor_free_t10_c12.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.55))

    ts = list(range(5, 21))
    # Asymptotic scaling profiles (unit leading constant for clean exponent comparison)
    lu_minor = [math.log10((t ** 3) * (math.log(t) ** 1.5)) for t in ts]
    song_minor = [math.log10((t ** 5) * (math.log(t) ** 1.5)) for t in ts]
    lu_tk = [math.log10(t ** 7) for t in ts]
    ax1.plot(ts, lu_tk, color="#d95f02", lw=2.0, ls=":", label=r"$TK_t$-free (Thm. 1.1a): $t^7$")
    ax1.plot(ts, song_minor, color="#7570b3", lw=2.0, ls="--", label=r"Song (2026) $K_t$-minor: $t^5(\log t)^{3/2}$")
    ax1.plot(ts, lu_minor, color="#1b5e9c", lw=2.2, label=r"Lu Thm. 1.1c $K_t$-minor: $t^3(\log t)^{3/2}$")
    ax1.set_title(r"(a) Max-Degree Exponent Improvement (Sec. 4)")
    ax1.set_xlabel("Excluded clique size $t$")
    ax1.set_ylabel(r"$\log_{10}$ scaling profile")
    ax1.set_ylim(2.0, 11.4)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94)
    ax1.grid(alpha=0.25)

    # Panel (b): Live Prop. 4.2 exact closed-form cubic degree ceiling D_closed_ub = 2*((1+c)(5c^2-4c)+4tc+3t)
    cs = [3, 4, 6, 8, 10, 12]
    d_ubs = [2 * ((1 + c) * (5 * c * c - 4 * c) + 4 * (c + 2) * c + 3 * (c + 2)) for c in cs]
    # Note: for C11 (t=5, c=3) and C12 (t=10, c=12) use exact live values!
    c11_d = r11["D_closed_ub"][0] / r11["D_closed_ub"][1]
    c12_d = r12["D_closed_ub"][0] / r12["D_closed_ub"][1]
    ax2.plot(cs, d_ubs, marker="o", ms=5.0, color="#238b45", lw=2.0, label=r"Prop. 4.2 closure ($t = c+2$)")
    ax2.scatter([3, 12], [c11_d, c12_d], color="#e6550d", s=65, zorder=5, label="Live certified C11, C12")
    ax2.annotate(f"C11 ($c=3, D\\leq {int(c11_d)}$)", xy=(3, c11_d), xytext=(3.6, 5600),
                 arrowprops={"arrowstyle": "->", "lw": 0.9, "color": "#444"}, fontsize=8.0)
    ax2.annotate(f"C12 ($c=12, D\\leq {int(c12_d)}$)", xy=(12, c12_d), xytext=(5.5, 16500),
                 arrowprops={"arrowstyle": "->", "lw": 0.9, "color": "#444"}, fontsize=8.0)
    ax2.set_title(r"(b) Exact Prop. 4.2 Cubic Degree Closure $O(c^3)$")
    ax2.set_xlabel(r"Minor-free edge-density constant $c$")
    ax2.set_ylabel(r"Exact closed-form degree bound $D_{\max}$")
    ax2.set_ylim(-500, 21500)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax2.grid(alpha=0.25)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_prop42_refinement_comparison.png")
    plt.close(fig)


def fig3_ramsey_and_bonnet_myers() -> None:
    """Figure 3: Lemma 5.1 Ramsey growth & Sec. 7 Corollary 1.3 Bonnet-Myers diameter/volume bounds."""
    r13 = verify_file(CERTS_DIR / "C13_lemma51_codegree_ramsey_t5.json")
    r14 = verify_file(CERTS_DIR / "C14_lemma51_codegree_ramsey_t7.json")
    r15 = verify_file(CERTS_DIR / "C15_cor13_bonnet_myers_small_delta.json")
    r16 = verify_file(CERTS_DIR / "C16_cor13_bonnet_myers_planar_and_large.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.55))

    # Panel (a): Live Lemma 5.1 decimal digits of Ramsey |U| and |W| upper bounds (C13 vs C14)
    lbls = ["C13 ($t=5, E=10$)\n$|U|$ UB digits", "C13 ($t=5, E=10$)\n$|W|$ UB digits",
            "C14 ($t=7, E=20$)\n$|U|$ UB digits", "C14 ($t=7, E=20$)\n$|W|$ UB digits"]
    digs = [r13["ramsey_U_digits"], r13["W_ub_digits"], r14["ramsey_U_digits"], r14["W_ub_digits"]]
    cols = ["#4292c6", "#08519c", "#fd8d3c", "#d94701"]
    bars = ax1.bar(range(4), digs, color=cols, width=0.55)
    for bar, d in zip(bars, digs):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, d + 0.4, str(d), ha="center", va="bottom", fontsize=7.8)
    ax1.set_xticks(range(4))
    ax1.set_xticklabels(["C13 $|U|$", "C13 $|W|$", "C14 $|U|$", "C14 $|W|$"])
    ax1.set_ylim(0, max(digs) + 4)
    ax1.set_ylabel("Decimal digits of exact upper bound")
    ax1.set_title("(a) Lemma 5.1 Codegree-Ramsey Bounds (C13 & C14)")
    ax1.grid(axis="y", alpha=0.25)

    # Panel (b): Corollary 1.3 Bonnet-Myers diameter bound 2*Delta*(Delta-1) across Delta=3..20
    ds = [3, 4, 5, 6, 8, 9, 10, 12, 15, 17]
    diams = [2 * d * (d - 1) for d in ds]
    ax2.plot(ds, diams, marker="s", ms=4.8, color="#1b5e9c", lw=2.0, label=r"Bonnet--Myers $\mathrm{diam}(G) \leq 2\Delta(\Delta-1)$")
    ax2.scatter([9, 17], [2 * 9 * 8, 2 * 17 * 16], color="#cb181d", s=65, zorder=5, label=r"Outerplanar ($\Delta\leq 9$) & Planar ($\Delta\leq 17$)")
    ax2.annotate(r"$\Delta=9: \mathrm{diam}\leq 144$", xy=(9, 144), xytext=(4.0, 260),
                 arrowprops={"arrowstyle": "->", "lw": 0.9, "color": "#444"}, fontsize=8.0)
    ax2.annotate(r"$\Delta=17: \mathrm{diam}\leq 544$", xy=(17, 544), xytext=(9.2, 480),
                 arrowprops={"arrowstyle": "->", "lw": 0.9, "color": "#444"}, fontsize=8.0)
    ax2.set_title(r"(b) Cor. 1.3 Diameter Bound $2\Delta(\Delta-1)$ (C15 & C16)")
    ax2.set_xlabel(r"Maximum degree $\Delta$")
    ax2.set_ylabel("Certified diameter upper bound")
    ax2.set_ylim(0, 650)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax2.grid(alpha=0.25)

    assert len(lbls) == 4 and r15["max_diam_ub"] == 180 and r16["min_diam_ub"] == 144
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_ramsey_and_bonnet_myers.png")
    plt.close(fig)


def main() -> int:
    fig1_sharp_joins_and_lemma33()
    fig2_prop42_refinement_comparison()
    fig3_ramsey_and_bonnet_myers()
    print(f"Generated 3 figures in {FIG_DIR}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
